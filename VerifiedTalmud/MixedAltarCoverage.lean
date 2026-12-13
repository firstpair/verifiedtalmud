import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 15a:9-11. Rabbi Yohanan transmits a juxtaposition prompting a mixed application pattern.
MODEL: Count one double coverage per burnt-style application and one per sin-style application. Assume both styles and exactly four total coverages, not two complete cycles.
-/
namespace Talmud.MixedAltarCoverage
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<a ∧ 0<b ∧ 2*a+b=4)

theorem criterion (a b : Nat) :
    test «rabbi-yochanan-b-napacha» a b ↔ a=1 ∧ b=2 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (q : test «rabbi-yochanan-b-napacha» a b) :
    a+b=3 ∧ ¬test «rabbi-yochanan-b-napacha» (2*a) (2*b) ∧ 2*(2*a)+2*b=8 := by
  simp [test] at * <;> grind

end Talmud.MixedAltarCoverage
