import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 33b:9. Rav Ashi answers the challenge to Rabbi Eliezer by restricting the cited permission to a patched barrel.
MODEL: Assume the stated purpose of obtaining food. Distinguish the absence of vessel-making intent from the added vessel condition. Failure to meet the model removes this permission alone.
-/
namespace Talmud.PatchedBarrelLimit
open Catalog

def test (v w : Person) (i p : Prop) := v=«rav-ashi» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (¬i ∧ p)

theorem criterion (i p : Prop) :
    (¬i ∧ ¬test «rav-ashi» «rabbi-eliezer-b-hyrcanus» i p) ↔ ¬i ∧ ¬p := by
  simp [test,«rav-ashi»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (i p : Prop) (q : ¬test «rav-ashi» «rabbi-eliezer-b-hyrcanus» i p) :
    (test «rav-ashi» «rabbi-eliezer-b-hyrcanus» False p ∨ test «rav-ashi» «rabbi-eliezer-b-hyrcanus» i True) ↔ (i ↔ p) := by
  simp [test,«rav-ashi»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.PatchedBarrelLimit
