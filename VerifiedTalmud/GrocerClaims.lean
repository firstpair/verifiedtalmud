import VerifiedTalmud.Catalog

namespace Talmud.GrocerClaims
open Catalog
set_option autoImplicit false

/-! Shevuot 7:5:1–4. Assume a single instruction to the
grocer, one disputed delivery, and no direct introduction
of payees to grocer. A ledger entry alone is not this case. -/
inductive Procedure where | ordinary | faceToFace | none
  deriving DecidableEq

def speaker : Procedure → Option Person
  | .ordinary => none
  | .faceToFace => some «rabi»
  | .none => some «rabbi-shimon-b-nannas»

def collect (v : Procedure) (swears together : Prop) :=
  v = .none ∨ (swears ∧ (v = .faceToFace → together))

theorem presence (v : Procedure) (h : speaker v = some «rabi») (a b together : Prop) :
    (collect .ordinary a together ∧ collect .ordinary b together ∧
     ¬ (collect v a together ∧ collect v b together)) ↔ a ∧ b ∧ ¬ together := by
  cases v <;> simp [speaker,«rabi»,«rabbi-shimon-b-nannas»,collect] at *
  grind

theorem no_oath (v : Procedure) :
    (∀ together, collect v False together) ↔ speaker v = some «rabbi-shimon-b-nannas» := by
  cases v <;> simp [speaker,«rabi»,«rabbi-shimon-b-nannas»,collect]

/-- The grocer affirms delivery. The payee denies receipt.
Assume these concern exactly the same binary event. -/
def truthful (a b delivered : Prop) := (a → delivered) ∧ (b → ¬ delivered)

theorem false_oath_risk (v : Procedure) (a b together delivered : Prop)
    (paid : collect v a together ∧ collect v b together)
    (truth : truthful a b delivered) :
    speaker v = some «rabbi-shimon-b-nannas» := by
  unfold truthful at truth
  cases v <;> simp [speaker,collect] at * <;> grind

theorem safe_collection (v : Procedure) (together delivered : Prop) :
    (∃ a b, collect v a together ∧ collect v b together ∧ truthful a b delivered) ↔
    speaker v = some «rabbi-shimon-b-nannas» := by
  constructor
  · rintro ⟨a,b,p,q,t⟩
    exact false_oath_risk v a b together delivered ⟨p,q⟩ t
  · intro h
    have k := (no_oath v).mpr h together
    exact ⟨False,False,k,k,by simp [truthful]⟩

theorem same_receipts (a b together : Prop) :
    (∀ v, collect v a together ∧ collect v b together) ↔ a ∧ b ∧ together := by
  constructor
  · intro h
    have k := h .faceToFace
    simp [collect] at k
    grind
  · intro h v
    exact ⟨Or.inr ⟨h.1,fun _ => h.2.2⟩, Or.inr ⟨h.2.1,fun _ => h.2.2⟩⟩

end Talmud.GrocerClaims
