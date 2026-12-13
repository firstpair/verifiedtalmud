import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 55a:7. Rava’s reported distinction rejects extending the removal ruling to perforation.
MODEL: Compare the two mutually exclusive case descriptions in the initial report only.
-/
namespace Talmud.SpleenDistinction
open Catalog

def test (v : Person) (removed perforated : Prop) := v=«rava» ∧ removed ∧ ¬perforated

theorem difference (r p : Prop) (h : ¬(r ∧ p)) :
    ((r ∨ p) ∧ ¬test «rava» r p) ↔ p := by
  simp [test] at * <;> grind

theorem exhaust (r p : Prop) (h : ¬(r ↔ p)) :
    (test «rava» r p ↔ ¬p) ∧ ¬(test «rava» r p ↔ test «rava» p r) := by
  simp [test] at * <;> grind

end Talmud.SpleenDistinction
