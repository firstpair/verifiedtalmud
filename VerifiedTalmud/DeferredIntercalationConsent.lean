import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 11a:10. The court makes intercalation conditional on the absent Rabban Gamliel’s consent, which he later gives.
MODEL: Compare conditional approval with an immediate-consent requirement, assuming no other procedural obstacle.
-/
namespace Talmud.DeferredIntercalationConsent
open Catalog

def test (v : Person) (court prior later deferred : Prop) := v=«rabban-gamliel» ∧ court ∧ (prior ∨ deferred ∧ later)

theorem criterion (c p l : Prop) :
    test «rabban-gamliel» c p l True ∧ ¬test «rabban-gamliel» c p l False ↔ c ∧ ¬p ∧ l := by
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    (∀ l : Prop, test «rabban-gamliel» c p l True) ↔ c ∧ p := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h l
    simp [test,h.1,h.2]

end Talmud.DeferredIntercalationConsent
