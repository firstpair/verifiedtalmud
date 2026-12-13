import VerifiedTalmud.Catalog

namespace Talmud.PraisedConclusion
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:3:3.
MODELING: Formalize Samuel’s inclusion aim, the suggested imperative exclusion and Abun’s exception for the closing formula. -/

def aim (p : Person) (included : Prop) := p=«shmuel-(amora)» ∧ included

def reply (p : Person) (imperative : Prop) (praised : Prop) (included : Prop) := p=«rabbi-abun-jerusalem» ∧ (included ↔ ¬imperative ∨ praised)

theorem necessaryClose (imperative : Prop) (praised : Prop) (included : Prop) : reply «rabbi-abun-jerusalem» imperative praised included → imperative → aim «shmuel-(amora)» included → praised := by
  unfold aim reply at *
  grind

theorem apparentConflict (imperative : Prop) (praised : Prop) (included : Prop) : reply «rabbi-abun-jerusalem» imperative praised included → (aim «shmuel-(amora)» included ∧ imperative ↔ imperative ∧ praised) := by
  unfold aim reply at *
  grind

end Talmud.PraisedConclusion
