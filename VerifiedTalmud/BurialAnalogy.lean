import VerifiedTalmud.Catalog

namespace Talmud.BurialAnalogy
open Catalog

/- SOURCE: Nazir 48a:7–9.
MODELING: Compare two hypothetical explanations of the High Priest’s permission. The first generalizes down from permanent status. The rival denies extension where an offering is due. -/

def general (lifelong : Prop) (permission : Prop) := ¬lifelong → permission

def limit (offering : Prop) (permission : Prop) := offering → ¬permission

theorem oppositeImplications (lifelong : Prop) (offering : Prop) (permission : Prop) : ¬lifelong → offering → (general lifelong permission ↔ ¬limit offering permission) := by
  unfold general limit at *
  grind

theorem independentText (lifelong : Prop) (offering : Prop) (permission : Prop) : permission → limit offering permission → ¬offering ∧ general lifelong permission := by
  unfold general limit at *
  grind

end Talmud.BurialAnalogy
