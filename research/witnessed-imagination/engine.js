'use strict';

const models = Object.freeze(['spring','magnet','empty']);
const cost = Object.freeze({press:1,scan:2,inspect:5});
const outcomes = Object.freeze({press:['resistance','no resistance'],scan:['magnetic','nonmagnetic'],inspect:models});
const actual = (action, h) => action==='press' ? (h==='empty'?'no resistance':'resistance')
 : action==='scan' ? (h==='magnet'?'magnetic':'nonmagnetic') : h;
const entropy = ps => -ps.reduce((s,p)=>s+(p>0?p*Math.log2(p):0),0);
const likelihood = (action,h,o) => {
  const match=actual(action,h)===o;
  return action==='scan' ? (match?.99:.01) : Number(match);
};

function lab(hidden) {
  if(!models.includes(hidden)) throw Error('Unknown simulator fixture');
  const tickets=new WeakSet(), consumed=new WeakSet(), issued=new Set();
  const observations=[], excluded=[], imagination=new Set();
  let index=0, confirmed=null, belief=Object.fromEntries(models.map(h=>[h,1/models.length]));
  const checked=new Set();
  const sensor=Object.freeze({run(action){
    if(!Object.hasOwn(cost,action)) throw Error('Unknown probe');
    if(issued.has(action)) throw Error('Duplicate physical probe is not independent evidence');
    issued.add(action);
    const ticket=Object.freeze({receipt:++index,source:'simulated instrument',action,outcome:actual(action,hidden)});
    tickets.add(ticket);return ticket;
  }});
  function forecast(action){
    if(!Object.hasOwn(cost,action)) throw Error('Unknown probe');
    return Object.freeze(Object.fromEntries(outcomes[action].map(o=>[o,models.reduce((s,h)=>s+belief[h]*likelihood(action,h,o),0)])));
  }
  function accept(ticket){
    if(!tickets.has(ticket)||consumed.has(ticket)) return false;
    consumed.add(ticket);checked.add(ticket.action);observations.push(ticket);
    if(ticket.action==='inspect'){
      confirmed=ticket.outcome;
      for(const h of models) if(h!==confirmed) excluded.push(Object.freeze({id:h,receipt:ticket.receipt,scope:'this mechanism; simulator fixture'}));
      belief=Object.fromEntries(models.map(h=>[h,Number(h===confirmed)]));
    } else if(confirmed===null){
      // A soft probe is not a certificate. A floor protects unresolved alternatives.
      const next=Object.fromEntries(models.map(h=>[h,belief[h]*Math.max(.01,likelihood(ticket.action,h,ticket.outcome))]));
      const z=Object.values(next).reduce((s,p)=>s+p,0);
      belief=Object.fromEntries(models.map(h=>[h,next[h]/z]));
    }
    return true;
  }
  function choose(budget=Infinity){
    if(confirmed!==null)return null;
    const ranked=Object.entries(cost).filter(([action,c])=>!checked.has(action)&&c<=budget).map(([action,c])=>{
      const p=forecast(action);
      const information=Math.max(0,entropy(Object.values(p))-models.reduce((s,h)=>s+belief[h]*entropy(outcomes[action].map(o=>likelihood(action,h,o))),0));
      return {action,cost:c,information,forecast:p,rank:information/c};
    }).sort((a,b)=>b.rank-a.rank||a.cost-b.cost);
    return ranked.length?Object.freeze(ranked[0]):null;
  }
  const brain=Object.freeze({
    imagine(h){if(typeof h!=='string'||!h.trim()) throw Error('A hypothesis needs a description');imagination.add(h);return Object.freeze({hypothesis:h,origin:'imagined',modeled:models.includes(h)});},
    imagined(){return Object.freeze([...imagination]);},
    accept,forecast,choose,
    snapshot(){return Object.freeze({observations:Object.freeze([...observations]),belief:Object.freeze({...belief}),confirmed,live:Object.freeze(models.filter(h=>belief[h]>0)),excluded:Object.freeze([...excluded]),scope:'closed-world simulator'});}
  });
  return Object.freeze({brain,sensor});
}

module.exports={lab};

if(require.main===module){
  const fixture=process.argv[2]||'spring';
  if(!models.includes(fixture)){console.error('Usage: node engine.js [spring|magnet|empty]');process.exit(2);}
  const {brain,sensor}=lab(fixture);
  console.log('IMAGINED:',brain.imagine('spring'),brain.imagine('a hidden motor'));
  console.log('BEFORE: confirmed =',brain.snapshot().confirmed);
  for(let budget=8,plan; (plan=brain.choose(budget));budget-=plan.cost){
    const observation=sensor.run(plan.action);
    brain.accept(observation);
    const s=brain.snapshot();
    console.log(JSON.stringify({probe:plan.action,forecast:plan.forecast,observed:observation,confirmed:s.confirmed,live:s.live}));
  }
  console.log('FINAL:',JSON.stringify(brain.snapshot()));
}
