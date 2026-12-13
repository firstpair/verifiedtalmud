import VerifiedTalmud.Catalog

namespace Talmud.StringentPractice
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:4:16.
MODELING: Yannai’s commendation as a conditional in the reported saying, without any empirical inference about longevity. -/

def claim (p : Person) (strict : Prop) (longLife : Prop) (good : Prop) := p=«rabbi-yannai» ∧ (strict → longLife ∧ good)

theorem separateAttributes (strict : Prop) (longLife : Prop) (good : Prop) : (strict → longLife) ∧ ¬claim «rabbi-yannai» strict longLife good ↔ strict ∧ longLife ∧ ¬good := by
  unfold claim at *
  grind

theorem noConverse  : claim «rabbi-yannai» False True True ∧ claim «rabbi-yannai» True True True := by
  unfold claim at *
  grind

end Talmud.StringentPractice
