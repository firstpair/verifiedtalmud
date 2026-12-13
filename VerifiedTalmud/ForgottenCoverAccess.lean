import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:7:6. Rav reads both the isolated stone cover and the one among barrels as cases of forgetting.
MODEL: Compare only the two instructions for tilting to dislodge the stone. Count lifting first in the crowded case only, assuming the same forgotten status.
-/
namespace Talmud.ForgottenCoverAccess
open Catalog

def test (v : Person) (f c l : Prop) := v=«rav» ∧ (f ∧ (l ↔ c))

theorem criterion (f c l : Prop) :
    test «rav» f c l ∨ test «rav» f c (¬l) ↔ f := by
  simp [test] at * <;> grind

theorem boundary (f c d e : Prop) (h : test «rav» f c e) :
    test «rav» f d (¬e) ↔ (d ↔ ¬c) := by
  simp [test] at * <;> grind

end Talmud.ForgottenCoverAccess
