import VerifiedTalmud.Catalog

namespace Talmud.PrivateCoercionException
open Catalog

/- SOURCE: Avodah Zarah 54a:4–5.
MODELING: Model the logical scope of Rava's textual reconciliation, distinguishing a general exception from a publicity qualification. No practical instruction follows. -/

def broad (coerced : Prop) (bar : Prop) := bar ↔ ¬coerced

def qualified (p : Person) (coerced : Prop) (publicCase : Prop) (bar : Prop) := p=rava ∧ (bar ↔ ¬coerced ∨ publicCase)

theorem caseThatSeparates (coerced : Prop) (publicCase : Prop) (bar : Prop) : ¬(broad coerced bar ↔ qualified rava coerced publicCase bar) ↔ coerced ∧ publicCase := by
  unfold broad qualified at *
  grind

theorem recoveringContext (coerced : Prop) (publicCase : Prop) (bar : Prop) : qualified rava coerced publicCase bar → (¬bar ↔ coerced ∧ ¬publicCase) := by
  unfold qualified at *
  grind

end Talmud.PrivateCoercionException
