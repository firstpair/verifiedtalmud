import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 3b:15-16. The Gemara rejects excluding priests from the shofar obligation because of year-round trumpet service.
MODEL: Compare a rule conflating the two instruments with one distinguishing them. No named speaker in this exchange.
-/
namespace Talmud.TrumpetInference
open Catalog

def excludes (trumpet shofar conflate : Prop) := shofar ∨ (trumpet ∧ conflate)

theorem gap (t s : Prop) :
    (excludes t s True ∧ ¬excludes t s False) ↔ t ∧ ¬s := by
  simp [excludes] at * <;> grind

theorem robust (t s : Prop) :
    (excludes t s True ↔ excludes t s False) ↔ (t → s) := by
  simp [excludes] at * <;> grind

end Talmud.TrumpetInference
