import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 17a:3-5. The Gemara contrasts Rav Hisda’s four cubits with Rabbi Pedat’s narrower account of prohibited approach.
MODEL: Track the scriptural objection only. Hold independent prohibition distinct from proximity under the second reading of the verse. Measure distance in whole cubits.
-/
namespace Talmud.ApproachDistanceContrast
open Catalog

def test (v : Person) (i : Prop) (d : Nat) := (v=«rav-chisda» ∧ (i ∨ d<4)) ∨ (v=«rabbi-pedat» ∧ i)

theorem criterion (i : Prop) (d : Nat) :
    (test «rav-chisda» i d ∧ ¬test «rabbi-pedat» i d) ↔ ¬i ∧ d≤3 := by
  simp [test,«rav-chisda»,«rabbi-pedat»] at * <;> grind

theorem boundary (i : Prop) (d k : Nat) (q : test «rav-chisda» i d) (p : ¬test «rabbi-pedat» i d) :
    (¬test «rav-chisda» i (d+k) ∧ ¬test «rabbi-pedat» i (d+k)) ↔ 0<k ∧ 4-d≤k := by
  simp [test,«rav-chisda»,«rabbi-pedat»] at * <;> grind

end Talmud.ApproachDistanceContrast
