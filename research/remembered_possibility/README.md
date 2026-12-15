# Intelligence Through Remembered Possibility

**Start with NEXT_THREAD.txt.** Attach the complete ZIP to a fresh coding thread and paste that short prompt. If the client cannot unpack ZIPs, extract locally and give it the two Markdown documents first.

1. Read Intelligence_Through_Remembered_Possibility.md for the originating question, hypotheses and mathematical limits.
2. Follow IMPLEMENTATION_PLAN.md for the build sequence and experimental gates.
3. Run the commands below from this directory with Python 3.11 or later. No installation needed. The first unfinished milestone is **2**, extending the benchmark.

## Verify the reference

```sh
python3 -m unittest discover -v
python3 -m rp.run > results/replay.json
diff -u results/reference.json results/replay.json
KEY=$(python3 -m rp.replay --store results/local.jsonl --learn)
python3 -m rp.replay --store results/local.jsonl --id "$KEY"
```

Expect 15 passing tests, an empty diff, and a final JSON object with pass=true, rule=[1,2,-3], checks=3, accuracy=1.0. The last two commands run in separate processes. The source evidence is reconstructed from a tiny fixed simulator during validation. This cost is outside the candidate counts.

## State of the project

Implemented milestones 0 and 1 for cover-v1 only. A learned conjunction is saved, verified, retrieved and used to prioritize later search. A direct learner without memory also solves the transfer task exactly. Raw candidate counts compare two orders of the same enumeration. No advantage over the best baseline, autonomous method discovery or general intelligence has been established.

The prototype uses fixed input roles, a hand-specified search grammar and an exact noise-free verifier. The store is for single-writer local fixtures. It has no production concurrency, security or scale guarantees. A checksum checks integrity, not truth. The full system, experiments and runtime integrations proposed in milestones 2–8 remain future work.
