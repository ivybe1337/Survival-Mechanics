"""Generate deterministic reference measurements."""
import json
from dataclasses import asdict
from .core import accuracy, conflict, dataset, fit, intersection_fit

def run():
    source = fit(dataset('source',0), 577)
    if source.rule is None or accuracy(source.rule, dataset('source',1)) != 1:
        raise RuntimeError("source gate failed")
    report = {'source':asdict(source), 'tasks':{}}
    for stage in ('transfer','unrelated'):
        train, test = dataset(stage,0), dataset(stage,1)
        variants = {'cold':(), 'reuse':source.rule,
                    'wrong_binding':(7,8), 'wrong_sign':(1,-2)}
        results = {}
        for name, parent in variants.items():
            sample = {}
            for budget in (16,577):
                model = fit(train,budget,parent)
                sample[str(budget)] = dict(asdict(model),
                    accuracy=accuracy(model.rule,test),
                    checks_including_source=source.checks+model.checks)
            results[name] = sample
        report['tasks'][stage] = dict(
            methods=results,
            direct_rule=intersection_fit(train),
            direct_accuracy=accuracy(intersection_fit(train),test), replay_accuracy=accuracy(source.rule,test),
            always_allow_accuracy=sum(y==0 for _,y in test)/len(test),
            hidden_bypass_witness=conflict(train+test,(0,1)))
    return report

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
