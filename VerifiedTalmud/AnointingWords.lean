import VerifiedTalmud.Catalog

namespace Talmud.AnointingWords
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:4:3.
MODELING: Abba Mari challenges deletion of the anointing case alone from the cited teaching. Apply his conditional constraint to retained readings. Do not settle the separate sanctions question. -/

def consistent (p : Person) (anoint : Prop) (drink : Prop) := p=«rebbi-abba-mari» ∧ (¬anoint → ¬drink)

theorem criterion (anoint : Prop) (drink : Prop) : ¬consistent «rebbi-abba-mari» anoint drink ↔ drink ∧ ¬anoint := by
  unfold consistent at *
  grind

theorem consequence (anoint : Prop) (drink : Prop) : consistent «rebbi-abba-mari» anoint drink ∧ consistent «rebbi-abba-mari» drink anoint ↔ (anoint ↔ drink) := by
  unfold consistent at *
  grind

end Talmud.AnointingWords
