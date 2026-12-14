import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 150a:1. Rav Dimi bar Yosef transmits Rabbi Elazar’s distinction between reservation for emancipation and for a marriage contract.
MODEL: Use land as a common sufficient reservation and movables as an additional basis in the emancipation setting alone, following the English explanation. Model significance of reservation, not its downstream effect.
-/
namespace Talmud.MovableReservationContrast
open Catalog

def test (v w : Person) (l m e : Prop) := v=«rav-dimi-b-yosef» ∧ w=«rabbi-elazar-b-pedat» ∧ (l ∨ m ∧ e)

theorem criterion (l m : Prop) :
    test «rav-dimi-b-yosef» «rabbi-elazar-b-pedat» l m True ∧ ¬test «rav-dimi-b-yosef» «rabbi-elazar-b-pedat» l m False ↔ ¬l ∧ m := by
  simp [test,«rav-dimi-b-yosef»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (l m e : Prop) (h : test «rav-dimi-b-yosef» «rabbi-elazar-b-pedat» l m e) :
    test «rav-dimi-b-yosef» «rabbi-elazar-b-pedat» l False e ↔ test «rav-dimi-b-yosef» «rabbi-elazar-b-pedat» l m (¬e) := by
  simp [test,«rav-dimi-b-yosef»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.MovableReservationContrast
