import VerifiedTalmud.Catalog

namespace Talmud.TowelIntention
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:2:6.
MODELING: Take the report of Yohanan on women's cloths, the extension to men's cloths, and the concluding condition on towels as distinct textual steps in the specified mixture case. -/

def starting (p : Person) (garment : Prop) (women : Prop) (forbidden : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (garment ∧ women → forbidden)

def parallel (garment : Prop) (women : Prop) (forbidden : Prop) := garment ∧ ¬women → forbidden

def limit (garment : Prop) (forbidden : Prop) := forbidden → garment

theorem combiningTheClauses (garment : Prop) (women : Prop) (forbidden : Prop) : starting «rabbi-yochanan-b-napacha» garment women forbidden → parallel garment women forbidden → limit garment forbidden → (forbidden ↔ garment) := by
  unfold starting parallel limit at *
  grind

theorem addedScope (garment : Prop) (women : Prop) (forbidden : Prop) : starting «rabbi-yochanan-b-napacha» garment women forbidden ∧ ¬parallel garment women forbidden ↔ garment ∧ ¬women ∧ ¬forbidden := by
  unfold starting parallel at *
  grind

end Talmud.TowelIntention
