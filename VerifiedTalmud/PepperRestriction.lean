import VerifiedTalmud.Catalog

namespace Talmud.PepperRestriction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:5:6.
MODELING: Yannai’s limitation and the broader reading. Treat pepper and salt as members of the relevant list. -/

def limited (p : Person) (pepper : Prop) (salt : Prop) := p=«rabbi-yannai» ∧ (pepper ∨ salt)

def allCases (listed : Prop) := listed

def inList (pepper : Prop) (salt : Prop) (listed : Prop) := (pepper ∨ salt) → listed

theorem noReversal (pepper : Prop) (salt : Prop) (listed : Prop) : inList pepper salt listed → limited «rabbi-yannai» pepper salt → allCases listed := by
  unfold limited allCases inList at *
  grind

theorem discriminatingItem (pepper : Prop) (salt : Prop) (listed : Prop) : inList pepper salt listed → ((limited «rabbi-yannai» pepper salt ↔ allCases listed) ↔ (listed → pepper ∨ salt)) := by
  unfold limited allCases inList at *
  grind

end Talmud.PepperRestriction
