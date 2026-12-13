import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:2:4. Rav allows either parent to testify while the child is still in public. Later the two together count as two witnesses.
MODEL: Consider parental testimony only with no other witnesses.
-/
namespace Talmud.ParentWitnesses
open Catalog

def test (v : Person) (removed father mother : Prop) := v=«rav» ∧ (father ∨ mother) ∧ (removed → father ∧ mother)

theorem change (a b : Prop) :
    test «rav» False a b ∧ ¬test «rav» True a b ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

theorem stable (a b : Prop) :
    (∀ r, test «rav» r a b) ↔ a ∧ b := by
  constructor
  · intro h; exact (h True).2.2 trivial
  · intro h r; exact ⟨rfl,Or.inl h.1,fun _ => h⟩

end Talmud.ParentWitnesses
