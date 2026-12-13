import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 18a:6-7. The baraitot supporting Rav and Samuel measure three months from receipt and writing respectively.
MODEL: Count whole months from writing with delivery at d, no intervening seclusion, and require receipt before remarriage even under the earlier clock. Compare the two settings on that assumption.
-/
namespace Talmud.DivorceTransitClock
open Catalog

def test (v : Person) (d t : Nat) := d≤t ∧ ((v=«rav» ∧ d+3≤t) ∨ (v=«shmuel-(amora)» ∧ 3≤t))

theorem criterion (d t : Nat) :
    test «shmuel-(amora)» d t ∧ ¬test «rav» d t ↔ max d 3≤t ∧ t<d+3 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d : Nat) :
    (test «shmuel-(amora)» d d ↔ 3≤d) ∧ d+3-max d 3=min d 3 := by
  simp [test, «rav», «shmuel-(amora)»] <;> omega

end Talmud.DivorceTransitClock
