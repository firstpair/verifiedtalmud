import VerifiedTalmud.Catalog

namespace Talmud.IrreversibleMark
open Catalog

/- SOURCE: Shabbat 107b:4.
MODELING: Use Rabbi's argument to Levi as two necessary conditions. The rejected reading as markings would have called for a different expression, and the proposed category requires permanence. -/

def reading (p : Person) (reversible : Prop) (qualifies : Prop) (spots : Prop) (wording : Prop) := p=rabi ∧ (spots → wording) ∧ (qualifies → ¬reversible)

def contrast (qualifies : Prop) (spots : Prop) := spots ∨ qualifies

theorem eliminationByWording (reversible : Prop) (qualifies : Prop) (spots : Prop) (wording : Prop) : reading rabi reversible qualifies spots wording → contrast qualifies spots → ¬wording → qualifies ∧ ¬reversible := by
  unfold reading contrast at *
  grind

theorem oppositeReconstruction (reversible : Prop) (qualifies : Prop) (spots : Prop) (wording : Prop) : reading rabi reversible qualifies spots wording → contrast qualifies spots → reversible → spots ∧ wording := by
  unfold reading contrast at *
  grind

end Talmud.IrreversibleMark
