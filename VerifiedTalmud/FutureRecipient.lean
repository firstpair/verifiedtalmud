import VerifiedTalmud.Catalog

namespace Talmud.FutureRecipient
open Catalog

/- SOURCE: Bava Batra 141b:4–6.
MODELING: Test the rejected attribution to Meir by allowing arbitrary extensions of his rule. Require a future object to be transferable to an existing recipient, leaving the converse case open. -/

def fits (p : Person) (rule : Prop → Prop → Prop) := p=«rabbi-meir» ∧ rule False True

theorem countermodels : ∃ f g, fits «rabbi-meir» f ∧ fits «rabbi-meir» g ∧ f True False ∧ ¬g True False := by
  refine ⟨fun _ _ => True, fun _ b => b, ?_⟩
  unfold fits; grind

theorem conditional (f : Prop → Prop → Prop) (h : fits «rabbi-meir» f) (s : ∀ a b, f a b → f b a) : f True False := by
  exact s _ _ h.2

end Talmud.FutureRecipient
