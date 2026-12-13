import VerifiedTalmud.Catalog

namespace Talmud.PreparationAndFinish
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 12:1:8.
MODELING: Model Ada's proposed alignment with Yehuda as a sufficient effect of actual leveling. Contrast the harvest objection for mere preparations. No ruling on other acts follows. -/

def weaving (p : Person) (leveled : Prop) (liable : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (leveled → liable)

def objection (prepared : Prop) (leveled : Prop) (liable : Prop) := prepared ∧ ¬leveled → ¬liable

theorem effectDecides (prepared : Prop) (leveled : Prop) (liable : Prop) : weaving «rabbi-yehudah-b-ilai» leveled liable → objection prepared leveled liable → prepared → (liable ↔ leveled) := by
  unfold weaving objection at *
  grind

theorem limitOfTheAnalogy (prepared : Prop) : ¬prepared → weaving «rabbi-yehudah-b-ilai» False True ∧ objection prepared False True := by
  unfold weaving objection at *
  grind

end Talmud.PreparationAndFinish
