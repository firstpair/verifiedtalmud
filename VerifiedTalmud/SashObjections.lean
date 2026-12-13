import VerifiedTalmud.Catalog

namespace Talmud.SashObjections
open Catalog

/- SOURCE: Zevachim 19a:3–5.
MODELING: Consider the small sash in the Temple without the separate blood-extraction issue. Track extra clothing under Rabbi Yohanan and the distinct interposition objection as posed, with the two stated escapes. Freedom from both objections is only local. -/

def extra (p : Person) (clothesSite : Prop) := p=«rabbi-yochanan-b-napacha» ∧ clothesSite

def interposes (rightHand : Prop) (serviceSite : Prop) := rightHand ∧ serviceSite

theorem separateObjections (clothesSite : Prop) (rightHand : Prop) (serviceSite : Prop) : ¬extra «rabbi-yochanan-b-napacha» clothesSite ∧ ¬interposes rightHand serviceSite ↔ ¬clothesSite ∧ (¬rightHand ∨ ¬serviceSite) := by
  unfold extra interposes at *
  grind

theorem whenSwitchingHandsHelps (clothesSite : Prop) (serviceSite : Prop) : (extra «rabbi-yochanan-b-napacha» clothesSite ∨ interposes True serviceSite) ∧ ¬(extra «rabbi-yochanan-b-napacha» clothesSite ∨ interposes False serviceSite) ↔ ¬clothesSite ∧ serviceSite := by
  unfold extra interposes at *
  grind

end Talmud.SashObjections
