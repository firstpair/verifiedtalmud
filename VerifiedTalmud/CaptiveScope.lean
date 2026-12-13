import VerifiedTalmud.Catalog

namespace Talmud.CaptiveScope
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:2:1–2.
MODELING: Compare readings of Judah’s exception only for a fine and eating teruma. Lakish includes the latter. Exclude the intervening separate report on marriage settlements. -/

def applies (p : Person) (fine : Prop) (teruma : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (fine)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (fine ∨ teruma))

theorem contrast (fine : Prop) (teruma : Prop) : applies «rabbi-shimon-b-lakish» fine teruma ∧ ¬applies «rabbi-yochanan-b-napacha» fine teruma ↔ teruma ∧ ¬fine := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold applies; grind

theorem intersection (fine : Prop) (teruma : Prop) : (teruma → fine) → (applies «rabbi-yochanan-b-napacha» fine teruma ↔ applies «rabbi-shimon-b-lakish» fine teruma) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold applies; grind

end Talmud.CaptiveScope
