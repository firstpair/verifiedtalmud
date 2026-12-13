import VerifiedTalmud.Catalog

namespace Talmud.EarlierPlacePreserved
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:5:15.
MODELING: Model the board analogy as preserving the original precedence of Hoshaia's household. Compare the proposed reassignment upon marriage into the patriarchal family. -/

def continuity (hoshaiaFirst : Prop) (paziFirst : Prop) := hoshaiaFirst ∧ ¬paziFirst

def claim (paziFirst : Prop) (marriage : Prop) := marriage → paziFirst

theorem conflictOfCriteria (hoshaiaFirst : Prop) (paziFirst : Prop) (marriage : Prop) : continuity hoshaiaFirst paziFirst → (claim paziFirst marriage ↔ ¬marriage) := by
  unfold continuity claim at *
  grind

theorem costOfPromotion (hoshaiaFirst : Prop) (paziFirst : Prop) (marriage : Prop) : marriage → claim paziFirst marriage → ¬(hoshaiaFirst ∧ paziFirst) → ¬hoshaiaFirst ∧ ¬continuity hoshaiaFirst paziFirst := by
  unfold continuity claim at *
  grind

end Talmud.EarlierPlacePreserved
