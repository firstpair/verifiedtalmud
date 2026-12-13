import VerifiedTalmud.Catalog

namespace Talmud.FrankincenseAnalogy
open Catalog

/- SOURCE: Menachot 14b:13–14.
MODELING: Compare the two independent rabbinic parallels in the answer to Abaye. Each final variable denotes applicability of its respective precedent. -/

def concern (handful : Prop) (incense : Prop) (meal : Prop) (bowls : Prop) := (handful ∧ meal) ∨ (incense ∧ bowls)

def first (handful : Prop) (meal : Prop) := handful ∧ meal

theorem secondRoute (handful : Prop) (incense : Prop) (meal : Prop) (bowls : Prop) : concern handful incense meal bowls ∧ ¬first handful meal ↔ incense ∧ bowls ∧ (¬handful ∨ ¬meal) := by
  unfold concern first at *
  grind

theorem separateSupports (handful : Prop) (incense : Prop) (meal : Prop) (bowls : Prop) : handful → incense → (concern handful incense meal bowls ↔ meal ∨ bowls) := by
  unfold concern at *
  grind

end Talmud.FrankincenseAnalogy
