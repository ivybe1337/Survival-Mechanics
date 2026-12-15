"""Single-writer reference store for the finite fixture. Trusted local data only."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
from .core import dataset, accuracy


def canonical(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, allow_nan=False,
                      separators=(',', ':')).encode('utf-8')


def record_id(body):
    return hashlib.sha256(canonical(body)).hexdigest()


def validate(body, known):
    fields = {'version','goal','op','roles','rule','parents','evidence',
              'validation_accuracy','status'}
    if not isinstance(body,dict) or set(body)!=fields:
        raise ValueError("bad schema")
    if body['version']!='cover-v1' or body['goal']!='blocked_CP' or body['op']!='AND':
        raise ValueError("unsupported version, goal or operator")
    rule = body['rule']
    if (not isinstance(rule,list) or len(rule)>3 or
        any(type(i)!=int or not 1<=abs(i)<=8 for i in rule) or
        len(set(map(abs,rule)))!=len(rule) or rule!=sorted(rule,key=abs)):
        raise ValueError("invalid rule")
    if body['roles']!=['x'+str(abs(i)) for i in rule]:
        raise ValueError("role mismatch")
    parents=body['parents']
    if (not isinstance(parents,list) or any(type(i)!=str or i not in known for i in parents)
        or len(parents)!=len(set(parents))):
        raise ValueError("invalid parent")
    if body['evidence']!=['cover-v1/source/even','cover-v1/source/odd']:
        raise ValueError("missing evidence")
    score=body['validation_accuracy']
    if type(score) not in (int,float) or score!=accuracy(tuple(rule),dataset('source',1)):
        raise ValueError("invalid evidence score")
    if body['status'] not in ('validated','provisional'):
        raise ValueError('unknown status')
    if body['status']=='validated' and (score!=1 or accuracy(tuple(rule),dataset('source',0))!=1):
        raise ValueError('promotion gate failed')


def load(path):
    p=Path(path)
    index={}
    if not p.exists():
        return index
    for line_id,line in enumerate(p.read_bytes().splitlines(),1):
        try:
            item=json.loads(line)
            if set(item)!={'id','body'} or record_id(item['body'])!=item['id']:
                raise ValueError('checksum mismatch')
            validate(item['body'],set(index))
            index[item['id']]=item['body']
        except (ValueError,TypeError,KeyError) as e:
            raise ValueError(f'line {line_id}: {e}') from e
    return index


def append(path, body):
    p=Path(path)
    index=load(p)
    validate(body,set(index))
    key=record_id(body)
    if key in index:
        return key
    index[key]=body
    p.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as f:
        tmp=Path(f.name)
    try:
        with tmp.open('wb') as f:
            for i,b in index.items():
                f.write(canonical({'id':i,'body':b})+b'\n')
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp,p)
    finally:
        tmp.unlink(missing_ok=True)
    return key


def retrieve(index,goal,available_roles,k=4):
    if k<0:
        raise ValueError('negative retrieval limit')
    ranked=sorted((-b['validation_accuracy'],len(canonical(b)),i)
                  for i,b in index.items() if b['status']=='validated'
                  and b['goal']==goal and set(b['roles'])<=available_roles)
    return [i for _,_,i in ranked[:k]]
