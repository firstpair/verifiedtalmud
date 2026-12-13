import VerifiedTalmud.Catalog

namespace Talmud.CredibleReport
open Catalog
set_option autoImplicit false

/-! Rav Ashi proposes support for Rav, Rav Sheizvi an objection.
These are roles in the argument, not settled opinions about credibility. -/
inductive Case where | delivery | inspection | unspecified | specified
  deriving DecidableEq
def cited : Person → Case → Prop
  | p, .delivery => p = «rav»
  | p, .inspection => p = «rav-ashi»
  | p, .unspecified => p = «rav-sheizvi»
  | _, .specified => False

def byExposure (c : Case) := c ≠ .unspecified
def byOtherCause (c : Case) := c = .inspection ∨ c = .specified

theorem difference (c : Case) :
    (byExposure c ∧ ¬byOtherCause c) ↔ cited «rav» c := by
  cases c <;> simp [cited,byExposure,byOtherCause] <;> decide

theorem shared_predictions (p : Person) (c : Case)
    (h : cited p c) (k : p ≠ «rav») : byExposure c ↔ byOtherCause c := by
  cases c <;> simp_all [cited,byExposure,byOtherCause]

theorem no_forcing :
    ∃ accept : Case → Prop,
      (∀ c, cited «rav-ashi» c → accept c) ∧
      (∀ c, cited «rav-sheizvi» c → ¬accept c) ∧ accept .specified ∧
      ¬accept .delivery := by
  refine ⟨byOtherCause,?_,?_,Or.inr rfl,by simp [byOtherCause]⟩ <;>
    intro c <;> cases c <;> simp [cited,byOtherCause] <;> decide

theorem exact_test (c : Case) :
    (byExposure c ↔ byOtherCause c) ↔ c ≠ .delivery := by
  cases c <;> simp [byExposure,byOtherCause]

end Talmud.CredibleReport
