import VerifiedTalmud.Catalog

namespace Talmud.ConnectedChallenge
open Catalog

/- SOURCE: Bava Batra 9b:2–3.
MODELING: Model Sheshet’s initial inference from garments to a person and Ahadvoi bar Ami’s objection from a connected case. Treat connection as a possible exception to the inference. The underlying question is not decided by this objection. -/

def rule (p : Person) (connected garments person : Prop) :=
  garments → person ∨ (p=«rav-achadvoi-b-ami» ∧ connected)

theorem divergence (c g p : Prop) :
    (rule «rav-achadvoi-b-ami» c g p ∧ ¬rule «rav-sheshet» c g p) ↔ c ∧ g ∧ ¬p := by
  have n : «rav-sheshet» ≠ «rav-achadvoi-b-ami» := by decide
  unfold rule
  grind

theorem force (c g : Prop) :
    (∀ p, rule «rav-achadvoi-b-ami» c g p → p) ↔ g ∧ ¬c := by
  constructor
  · intro h
    have a := h False
    unfold rule at a
    grind
  · unfold rule
    grind

theorem exception (p : Prop) : rule «rav-achadvoi-b-ami» True True p := by
  unfold rule
  grind

end Talmud.ConnectedChallenge
