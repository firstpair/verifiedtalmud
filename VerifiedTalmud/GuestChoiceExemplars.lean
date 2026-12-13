import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:21. Elisha accepts hospitality and Samuel models independence. The teaching is variously attributed.
MODEL: Classify which example fits the guest’s wish and decision. No single obligatory course inferred.
-/
namespace Talmud.GuestChoiceExemplars
open Catalog

def test (v : Person) (willing takes : Prop) := v=«elisha» ∧ willing ∧ takes ∨ v=«samuel-(prophet)» ∧ ¬willing ∧ ¬takes

theorem criterion (w t : Prop) :
    (test «elisha» w t ∨ test «samuel-(prophet)» w t) ↔ (w ↔ t) := by
  simp [test,«elisha»,«samuel-(prophet)»] at * <;> grind

theorem boundary (w t : Prop) :
    test «elisha» w t ↔ test «samuel-(prophet)» (¬w) (¬t) := by
  simp [test,«elisha»,«samuel-(prophet)»] at * <;> grind

end Talmud.GuestChoiceExemplars
