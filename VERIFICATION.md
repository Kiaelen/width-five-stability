# Verification record

The serial source build on 27 December 2026 compiled all 39 project modules and checked the axiom lists of 27 public theorems. A separate replay of the resulting objects checked 1,321 declaration entries with zero skips. The two tables below reproduce the entries from the clean build and replay logs.

## Toolchain and reproduction

- The [Lean toolchain](lean-toolchain) is `leanprover/lean4:v4.24.0`. The recorded compiler was the `x86_64-w64-windows-gnu` release at commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`.
- The [Lake configuration](lakefile.toml) pins [Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [Lake manifest](lake-manifest.json) records every additional package revision.
- The serial build used one Lean thread with `-j1 -s32768 -DwarningAsError=true`. The imported Lean and library declarations are dependencies. The finite Python tests used CPython 3.14.8 with assertions enabled and site packages disabled.

For the recorded build procedure, point [replay.py](replay.py) at a standalone checkout of the pinned Mathlib revision with its build cache and its dependencies already available. Replace the example checkout location as needed. Run from the repository root. The build directory must be new.

    python replay.py --mathlib ../mathlib4 --lean lean --build clean-test3 --audit

This command compiles in import order, checks the public dependencies printed by the source modules and replays each module in its own import environment. For the alternative Lake procedure see [the rebuild instructions](README.md#rebuild-the-lean-proof). The Lake driver runs [Reports.lean](Reports.lean) separately. Both procedures use the same list of public statements.

### Input identity

The original build recorded SHA-256 digests of all 39 proof files, [Audit.lean](Audit.lean), [Reports.lean](Reports.lean), [replay.py](replay.py) and [theorems.json](theorems.json). The inputs were unchanged during the run. All 43 files in the release matched those recorded bytes before checkout line-ending conversion. The 39 compiled objects also matched the previous build byte for byte. Each object is rebuilt locally.

The following optional Python check computes a digest of these 43 inputs using repository-relative names and LF line endings. The expected result is `d51612edf143a17aab376eceda67b8371aecdbc3d227fa36fabc0085f13341fc`.

```python
from hashlib import sha256
from pathlib import Path

names = [p.as_posix() for p in Path("Lean5").glob("*.lean")]
names.extend(["Audit.lean", "Reports.lean", "replay.py", "theorems.json"])
lines = []
for name in sorted(names):
    data = Path(name).read_text(encoding="utf-8").encode("utf-8")
    lines.append(sha256(data).hexdigest() + "  " + name + "\n")
print(sha256("".join(lines).encode("utf-8")).hexdigest())
```

## Kernel replay by module

[Audit.lean](Audit.lean) invokes Lean’s own kernel again through `Lean.Environment.replay`. It reports any unsafe or partial declarations, and the Python drivers reject any such skips. Each count includes compiler-generated declarations from that module. Sibling modules can generate equal names, so the sum counts entries by module.

| Module | Entries checked | Skipped |
| --- | ---: | ---: |
| [ZDefs](Lean5/ZDefs.lean) | 25 | 0 |
| [ZFrame](Lean5/ZFrame.lean) | 41 | 0 |
| [ZEdges](Lean5/ZEdges.lean) | 21 | 0 |
| [ZDual](Lean5/ZDual.lean) | 14 | 0 |
| [ZCharge](Lean5/ZCharge.lean) | 12 | 0 |
| [ZCertA](Lean5/ZCertA.lean) | 10 | 0 |
| [ZCertB](Lean5/ZCertB.lean) | 30 | 0 |
| [ZCertC](Lean5/ZCertC.lean) | 30 | 0 |
| [ZCertD](Lean5/ZCertD.lean) | 30 | 0 |
| [ZCertE](Lean5/ZCertE.lean) | 35 | 0 |
| [ZHigh](Lean5/ZHigh.lean) | 30 | 0 |
| [ZRelabel](Lean5/ZRelabel.lean) | 24 | 0 |
| [ZNormalize](Lean5/ZNormalize.lean) | 18 | 0 |
| [ZNoHigh](Lean5/ZNoHigh.lean) | 18 | 0 |
| [ZAggregate](Lean5/ZAggregate.lean) | 9 | 0 |
| [ZBlock](Lean5/ZBlock.lean) | 50 | 0 |
| [ZExceptionalLocal](Lean5/ZExceptionalLocal.lean) | 33 | 0 |
| [ZExceptionalSum](Lean5/ZExceptionalSum.lean) | 36 | 0 |
| [ZExceptional](Lean5/ZExceptional.lean) | 8 | 0 |
| [ZUpper](Lean5/ZUpper.lean) | 19 | 0 |
| [ZLowerBase](Lean5/ZLowerBase.lean) | 34 | 0 |
| [ZLowerTables](Lean5/ZLowerTables.lean) | 183 | 0 |
| [ZLower](Lean5/ZLower.lean) | 13 | 0 |
| [ZUnique](Lean5/ZUnique.lean) | 18 | 0 |
| [ZFive](Lean5/ZFive.lean) | 35 | 0 |
| [ZCross](Lean5/ZCross.lean) | 15 | 0 |
| [ZShadow](Lean5/ZShadow.lean) | 22 | 0 |
| [ZThreshold](Lean5/ZThreshold.lean) | 58 | 0 |
| [ZDefectBase](Lean5/ZDefectBase.lean) | 12 | 0 |
| [ZSatTables](Lean5/ZSatTables.lean) | 120 | 0 |
| [ZSatBuild](Lean5/ZSatBuild.lean) | 17 | 0 |
| [ZSharpBase](Lean5/ZSharpBase.lean) | 47 | 0 |
| [ZClean](Lean5/ZClean.lean) | 16 | 0 |
| [ZNecessaryLocal](Lean5/ZNecessaryLocal.lean) | 21 | 0 |
| [ZNecessary](Lean5/ZNecessary.lean) | 14 | 0 |
| [ZSharpTail](Lean5/ZSharpTail.lean) | 14 | 0 |
| [ZSharp](Lean5/ZSharp.lean) | 9 | 0 |
| [ZRefined](Lean5/ZRefined.lean) | 44 | 0 |
| [ZRays](Lean5/ZRays.lean) | 136 | 0 |
| **Total** | **1,321** | **0** |

## Axiom dependencies

Each row below gives the output of `#print axioms` for one public statement, including transitive dependencies. The module shown is the file that printed the report during the serial build. The names and order agree with [the public list](theorems.json).

| Public theorem | Reporting module | Axioms |
| --- | --- | --- |
| `WidthFive.isGreatest` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.formula` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.twelve_by_five` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.one_third` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.period_eight` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.minimal` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.structural` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.optimal_structure` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.unique_partition` | [ZFive](Lean5/ZFive.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.thresholdSharp` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.joint_stability` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.full_channels` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.Saturated.joint` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.saturated_iff` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.saturated_forced` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.fixed_deficit_upper` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.fixed_deficit_attainment` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.fixed_deficit_channels` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.at_optimum` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.before_impossible` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.least_start` | [ZSharp](Lean5/ZSharp.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.refined_stability` | [ZRefined](Lean5/ZRefined.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.matching_iff` | [ZRefined](Lean5/ZRefined.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.whole_matching` | [ZRefined](Lean5/ZRefined.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.doubled_span_iff` | [ZRays](Lean5/ZRays.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.cone_bound` | [ZRays](Lean5/ZRays.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `WidthFive.optimal_rays` | [ZRays](Lean5/ZRays.lean) | `propext`, `Classical.choice`, `Quot.sound` |

The compiler also printed a separate diagnostic for `WidthFive.exceptional` in [ZExceptional](Lean5/ZExceptional.lean), with precisely `propext`, `Classical.choice` and `Quot.sound`. This accounts for 28 reports in the serial build, of which 27 are in [Reports.lean](Reports.lean).

## Finite Python tests

The [commands in the README](README.md#run-the-finite-checks) were run serially, including the extended counting tests.

- The integer checker reproduced all 65 packed certificates, 729 codes, 6,777 row inequalities and 39,025 pair inequalities. It tested the six facets, seven rays and eight consecutive residue witnesses for each deficit from zero through four. It also compared the equality formula with direct counts on 75 labelled row assignments, including two impossible cases.
- The matching test compared twelve prescribed row assignments with direct recursion. The 37-row example has 36 pairs, seven nonwhole rows and fourteen pairs with an occupied opposite corner.
- For each of the four values of $d$ from zero through three, two methods agreed on the counts by $(R,J,K)$ at nine orders. The sample of 93,928 templates through $d=12$ produced 755,446 rational evaluations, 136 cases with repeated denominator factors and 16,127 side exchanges.
- [Direct integer counting](newton_direct.md) covered $0\le d\le6$ and $0\le n\le2d+10$. The numbers of observed triples were 1, 3, 8, 17, 31, 50 and 78. All falling-factorial coefficients agreed with the template calculation through $d=3$. At $d=6$ three explicit grids exercise a repeated denominator.

The paper proves the real cone and counting results mathematically. The counting tests check finite instances. The [additional note](newton_intervals.md) derives the interval of positive coefficients from Appendix B. These arguments are outside the Lean formalization. A kernel replay uses the same kernel as the build and does not establish that the definitions capture the intended problem. The [definitions](Lean5/ZDefs.lean) and [theorem statements](Reports.lean) are available for direct inspection.
