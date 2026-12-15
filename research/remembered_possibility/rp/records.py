from .core import fit, accuracy, dataset


def learn():
    rule=fit(dataset('source',0),577).rule
    if rule is None:
        raise ValueError('no rule')
    score=accuracy(rule,dataset('source',1))
    return dict(version='cover-v1',goal='blocked_CP',op='AND',
                roles=['x'+str(abs(i)) for i in rule],rule=list(rule),
                parents=[],evidence=['cover-v1/source/even','cover-v1/source/odd'],
                validation_accuracy=score,status='validated' if score==1 else 'provisional')
