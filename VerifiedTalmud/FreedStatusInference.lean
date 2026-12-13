import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:4:3. Rabbi Elazar’s inquiry is answered by connecting eligibility, a fine and a marriage settlement.
MODEL: Use only the chain explicitly proposed in the response, not a classification of other cases.
-/
namespace Talmud.FreedStatusInference
open Catalog

def test (v : Person) (e f k : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((e → f) ∧ (f → k))

theorem criterion (e f k : Prop) (h : test «rabbi-elazar-b-pedat» e f k) :
    (e → k) ∧ (¬k → ¬e) := by
  simp [test] at * <;> grind

theorem boundary (e k : Prop) :
    (∃ f, test «rabbi-elazar-b-pedat» e f k) ↔ (e → k) := by
  constructor
  · rintro ⟨f,h⟩
    exact (criterion e f k h).1
  · intro h
    exact ⟨e,⟨rfl, id, h⟩⟩

end Talmud.FreedStatusInference
