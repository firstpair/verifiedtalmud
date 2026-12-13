import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 126b:11. Rabbi Yehuda includes contact with earth opposite flesh in the Mishnah’s mixed case.
MODEL: Use the textual hypothetical without any biological claim. Distinguish direct contact and aligned earth contact.
-/
namespace Talmud.EarthContact
open Catalog

def test (v : Person) (direct opposite : Prop) := direct ∨ (v=«rabbi-yehudah-b-ilai» ∧ opposite)

theorem extra (d a : Prop) :
    test «rabbi-yehudah-b-ilai» d a ∧ ¬d ↔ a ∧ ¬d := by
  simp [test] at * <;> grind

theorem uncertain (d : Prop) :
    (∀ a, test «rabbi-yehudah-b-ilai» d a) ↔ d := by
  constructor
  · intro h; simpa [test] using h False
  · intro h a; exact Or.inl h

end Talmud.EarthContact
