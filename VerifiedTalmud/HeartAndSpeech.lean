import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 54a:13. Rava distinguishes heart’s desire for one who merits from the need for expressed petition otherwise.
MODEL: Model two sufficient routes for the stated interpretation. No claim that every prayer is granted.
-/
namespace Talmud.HeartAndSpeech
open Catalog

def test (v : Person) (merit spoken : Prop) := v=«rava» ∧ (merit ∨ spoken)

theorem marginal (m : Prop) :
    (test «rava» m True ∧ ¬test «rava» m False) ↔ ¬m := by
  simp [test] at * <;> grind

theorem inverse (m s : Prop) (h : test «rava» m s) (k : ¬m) :
    s ∧ ¬test «rava» m (¬s) := by
  simp [test] at * <;> grind

end Talmud.HeartAndSpeech
