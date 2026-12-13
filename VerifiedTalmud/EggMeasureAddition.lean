import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4a:16-18. Rabbi Akiva’s combined measure is distinguished from Ben Azzai’s roasting time.
MODEL: Use additive whole time units and a constant swallowing duration for the comparison with three successive eggs. No modern duration assigned.
-/
namespace Talmud.EggMeasureAddition
open Catalog

def test (v : Person) (r s t : Nat) := v=«rabbi-akiva» ∧ t=r+s ∨ v=«shimon-b-azzai» ∧ t=r

theorem criterion (r s t : Nat) (q : test «rabbi-akiva» r s t) :
    (test «shimon-b-azzai» r s t ↔ s=0) ∧ t-r=s := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

theorem boundary (r s t : Nat) (q : test «rabbi-akiva» r s t) :
    t=3*s ↔ r=2*s := by
  simp [test,«rabbi-akiva»,«shimon-b-azzai»] at * <;> grind

end Talmud.EggMeasureAddition
