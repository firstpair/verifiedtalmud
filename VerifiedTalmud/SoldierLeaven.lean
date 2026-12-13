import VerifiedTalmud.Catalog

namespace Talmud.SoldierLeaven
open Catalog

/- SOURCE: Pesachim 5b:15.
MODELING: Rava treats responsibility to compensate for theft or loss as a substitute ownership ground for the cited leaven. Model the full pair of liabilities as sufficient only. -/

def soldierLeaven (p : Person) (theft : Prop) (loss : Prop) (remove : Prop) := p=rava ∧ ((theft ∧ loss → remove))

theorem criterion (theft : Prop) (loss : Prop) (remove : Prop) (h : soldierLeaven rava theft loss remove) (u : ¬remove) (t : theft) : ¬loss := by
  unfold soldierLeaven at *
  grind

theorem consequence (theft : Prop) (loss : Prop) : soldierLeaven rava theft loss True ∧ soldierLeaven rava theft loss False ↔ ¬theft ∨ ¬loss := by
  unfold soldierLeaven at *
  grind

end Talmud.SoldierLeaven
