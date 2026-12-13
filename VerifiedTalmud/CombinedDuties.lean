import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 48b:11-13. The discussion argues from the double status to the single for Rabbi Akiva and from single to double for Rabbi Yishmael.
MODEL: Represent the proposed directions for a met mitzva. Do not merge their textual derivations.
-/
namespace Talmud.CombinedDuties
open Catalog

def test (v : Person) (single both : Prop) := if v=«rabbi-akiva» then (both → single) else (single → both)

theorem equivalence (s b : Prop) :
    (test «rabbi-akiva» s b ∧ test «rabbi-yishmael-b-elisha» s b) ↔ (s ↔ b) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem asymmetry (s b : Prop) :
    (test «rabbi-akiva» s b ∧ ¬test «rabbi-yishmael-b-elisha» s b) ↔ s ∧ ¬b := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.CombinedDuties
