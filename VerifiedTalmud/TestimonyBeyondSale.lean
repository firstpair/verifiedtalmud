import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 155b:10-11. Ashi challenges a sale-based criterion with minors’ valid transactions. Mar Zutra invokes an independent witness requirement.
MODEL: Compare sale capacity alone with that capacity plus independent maturity within the movable property example.
-/
namespace Talmud.TestimonyBeyondSale
open Catalog

def test (v : Person) (respondent : Person) (qualified sale mature : Prop) := v=«rav-ashi» ∧ respondent=«mar-zutra» ∧ sale ∧ (qualified → mature)

theorem criterion (s m : Prop) :
    test «rav-ashi» «mar-zutra» False s m ∧ ¬test «rav-ashi» «mar-zutra» True s m ↔ s ∧ ¬m := by
  simp [test,«rav-ashi»,«mar-zutra»] at * <;> grind

theorem boundary (s : Prop) :
    (∀ m : Prop, test «rav-ashi» «mar-zutra» False s m ↔ test «rav-ashi» «mar-zutra» True s m) ↔ ¬s := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · intro h m
    simp [test,h]

end Talmud.TestimonyBeyondSale
