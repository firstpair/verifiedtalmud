import VerifiedTalmud.Catalog

namespace Talmud.CourtyardDisclaimer
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:1:3.
MODELING: Use Yannai’s requirement with the subsequent distinctions between effective writing and an expressly protected gift. Treat the exceptional branches as independent alternatives. -/

def sufficientDisclaimer (p : Person) (writing : Prop) (ineffective : Prop) (protectedGift : Prop) := p=«rabbi-yannai» ∧ ((writing ∧ ¬ineffective) ∨ protectedGift)

theorem ignoredWriting (writing : Prop) (ineffective : Prop) (protectedGift : Prop) : writing → (¬sufficientDisclaimer «rabbi-yannai» writing ineffective protectedGift ↔ ineffective ∧ ¬protectedGift) := by
  unfold sufficientDisclaimer at *
  grind

theorem marginalEffect (ineffective : Prop) (protectedGift : Prop) : sufficientDisclaimer «rabbi-yannai» True ineffective protectedGift ∧ ¬sufficientDisclaimer «rabbi-yannai» False ineffective protectedGift ↔ ¬ineffective ∧ ¬protectedGift := by
  unfold sufficientDisclaimer at *
  grind

end Talmud.CourtyardDisclaimer
