import VerifiedTalmud.Catalog

namespace Talmud.MaturityBenchmarks
open Catalog

/- SOURCE: Yevamot 105b:12.
MODELING: Compare the three stated benchmarks as thresholds. Their temporal order is a hypothesis, without assigning numerical ages or supplying a ruling. -/

def young (p : Person) (early : Nat) (age : Nat) := p=«rabbi-ammi» ∧ early≤age

def vows (p : Person) (vow : Nat) (age : Nat) := p=rava ∧ vow≤age

def finalTest (sign : Nat) (age : Nat) := sign≤age

theorem middleBand (early : Nat) (vow : Nat) (sign : Nat) (age : Nat) : early≤vow → vow≤age → age<sign → young «rabbi-ammi» early age ∧ vows rava vow age ∧ ¬finalTest sign age := by
  unfold young vows finalTest at *
  grind

theorem orderImplication (early : Nat) (vow : Nat) (sign : Nat) (age : Nat) : early≤vow → vow≤sign → finalTest sign age → young «rabbi-ammi» early age ∧ vows rava vow age := by
  unfold young vows finalTest at *
  grind

end Talmud.MaturityBenchmarks
