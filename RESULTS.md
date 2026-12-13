# Local reproduction, 2026-12-13

Exact checked transfer:
```
width=4 partitions=15 profiles=17 nodes=1165 positive=30613 negative=0 stored_zero=115442 max=13440 four_cycle=1
width=5 partitions=52 profiles=23 nodes=5813 positive=1995021 negative=0 stored_zero=5991142 max=266112000 four_cycle=1
```

Independent canonical-label width-five transfer:
```
special=1 marks=0,1 profiles=23 terminal_keys=3249 nodes=5813 pos=1995021 neg=0 zero=5991142 min=0 max=266112000
```

Exact edge-by-edge vs partition-DP controls:
```
PASS 49 exact controls; m=5 n=4: R=20610134446685418854100, lower=1364740650, covariance=-103907480543757931789/255163287577801584479403
```

Environment: g++ 14.2.0; Python 3.13.5. These are locally observed results of the algorithms; repository source was subsequently transcribed with result checks and minor formatting changes. CI, if available, is the check of repository copies. Failed stronger ansatz (width four, fully independent ordinary marked-column weights): 23,193 negative coefficients. This does not prove positive covariance. Lean binary not available locally; attempted GitHub download failed DNS. Official problem checker not run.
