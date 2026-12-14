import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 45b:8. Rav is reported to concede that possession defeats the inheritance claim under uncertainty.
MODEL: In the disputed case model proof as a necessary condition for displacing an incumbent, not a sufficient title rule.
-/
namespace Talmud.DoubtfulEstateTransfer
open Catalog

def test (v : Person) (i p t : Prop) := v=«rav» ∧ ((i ∧ t → p))

theorem criterion (i p : Prop) :
    test «rav» i p False ∧ ¬test «rav» i p True ↔ i ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (i t : Prop) (q : test «rav» i False t) :
    (¬test «rav» True False t ↔ t) ∧ (t → ¬i) := by
  simp [test] at * <;> grind

end Talmud.DoubtfulEstateTransfer
