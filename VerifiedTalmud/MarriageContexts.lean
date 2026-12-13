import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 90b:5-7. The Gemara reconciles the two readings of Malachi by distinguishing first and subsequent marriages.
MODEL: Represent applicability of the two interpretations under this reconciliation. No practical ruling.
-/
namespace Talmud.MarriageContexts
open Catalog

def test (v : Person) (first : Prop) := (first ↔ v=«rabbi-yochanan-b-napacha»)

theorem disjoint (f : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» f ∧ test «rabbi-yochanan-b-napacha» f) ∧ (test «rabbi-yehudah-b-ilai» f ∨ test «rabbi-yochanan-b-napacha» f) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem reconstruct (f g : Prop) :
    (test «rabbi-yehudah-b-ilai» f ∧ test «rabbi-yochanan-b-napacha» g) ∨ (test «rabbi-yehudah-b-ilai» g ∧ test «rabbi-yochanan-b-napacha» f) ↔ ¬(f ↔ g) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MarriageContexts
