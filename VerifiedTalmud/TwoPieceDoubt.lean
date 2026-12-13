import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 113a:12-14. Shmuel’s answer distinguishes general doubt from a choice between two pieces.
MODEL: Test only this prerequisite to the uncertain offering. No wider conclusion about competence or offerings.
-/
namespace Talmud.TwoPieceDoubt
open Catalog

def test (v : Person) (doubt two : Prop) := v=«shmuel-(amora)» ∧ doubt ∧ two

theorem failure (d t : Prop) :
    d ∧ ¬test «shmuel-(amora)» d t ↔ d ∧ ¬t := by
  simp [test] at * <;> grind

theorem inverse (t : Prop) :
    (∀ d, ¬test «shmuel-(amora)» d t → ¬d) ↔ t := by
  constructor
  · intro h; have k:=h True; simpa [test] using k
  · intro h d a b; exact a ⟨rfl,b,h⟩

end Talmud.TwoPieceDoubt
