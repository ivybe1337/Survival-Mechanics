function test(E) {
 const check=(name, f)=>{try{if(!f()) throw Error('assertion failed'); return [name,true]}catch(e){return [name,false,e.message]}};
 return [
 check('Repetition cannot create an observation',()=>{const x=E.lab('spring');const before=x.brain.snapshot();for(let i=0;i<100;i++)x.brain.imagine('spring');return JSON.stringify(before)===JSON.stringify(x.brain.snapshot())}),
 check('Ambiguous resistance leaves cause unresolved',()=>{const x=E.lab('spring');const b=x.brain;b.accept(x.sensor.run('press'));return b.snapshot().observations[0].outcome==='resistance'&&b.snapshot().live.includes('spring')&&b.snapshot().live.includes('magnet')&&b.snapshot().confirmed===null}),
 check('Active probe distinguishes live hypotheses',()=>{const x=E.lab('spring');const b=x.brain;b.accept(x.sensor.run('press'));return b.choose().action==='scan'&&b.choose().information>0}),
 check('Forged receipts and replay do not change knowledge',()=>{const x=E.lab('spring');const b=x.brain;const ticket=x.sensor.run('scan');const fake={...ticket};if(b.accept(fake)!==false||!b.accept(ticket))return false;const s=b.snapshot();return b.accept(ticket)===false&&JSON.stringify(s)===JSON.stringify(b.snapshot())}),
 check('Direct ground truth is scoped and auditable',()=>{const x=E.lab('magnet');const b=x.brain;b.accept(x.sensor.run('press'));b.accept(x.sensor.run('scan'));b.accept(x.sensor.run('inspect'));const s=b.snapshot();return s.confirmed==='magnet'&&s.live.join(',')==='magnet'&&s.observations.length===3&&s.excluded.some(e=>e.id==='spring'&&e.receipt===s.observations[2].receipt)}),
 check('Sensor receipts cannot cross worlds',()=>{const x=E.lab('spring'),y=E.lab('magnet');return y.brain.accept(x.sensor.run('inspect'))===false&&y.brain.snapshot().confirmed===null}),
 check('Predicted outcomes are visible before running a test',()=>{const {brain:b}=E.lab('spring');const p=b.forecast('press');return Math.abs(p.resistance-2/3)<1e-10&&b.snapshot().observations.length===0}),
 check('An intervention respects the declared cost budget',()=>{const {brain:b}=E.lab('spring');return b.choose(0)===null&&b.choose(1).action==='press'})
 ];
}
const results=test(require('./engine'));for(const [name,ok,error] of results) console.log(`${ok?'PASS':'FAIL'} ${name}${error?' — '+error:''}`);if(results.some(x=>!x[1]))process.exitCode=1;
