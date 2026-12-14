import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111a:8. Rabbi Elazar applies Isaiah’s promise to residents while another reading concerns those who suffer illness.
MODEL: Compare unconditional residence with restricting the promise to sick residents. Model sufficient conditions alone without ruling out other grounds of forgiveness.
-/
namespace Talmud.ResidenceReadingScope
open Catalog

def test (v : Person) (r f : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((r → f))

theorem criterion (r i f : Prop) :
    test «rabbi-elazar-b-pedat» (r ∧ i) f ∧ ¬test «rabbi-elazar-b-pedat» r f ↔ r ∧ ¬i ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (r i : Prop) :
    (∀ f : Prop, test «rabbi-elazar-b-pedat» (r ∧ i) f ↔ test «rabbi-elazar-b-pedat» r f) ↔ (r → i) := by
  simp [test] at * <;> constructor
  · intro h
    have z := h False
    grind
  · grind

end Talmud.ResidenceReadingScope
