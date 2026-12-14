import VerifiedTalmud.Catalog

namespace Talmud.AvianSpecificity
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 1:6:3.
MODELING: Distinguish Lakish's general teaching from Yohanan's concrete paired examples. Pair conclusions entail applicability to birds but not conversely. -/

def summaryRule (p : Person) (general : Prop) (ban : Prop) := p=«rabbi-shimon-b-lakish» ∧ general ∧ (general → ban)

def examples (p : Person) (pairs : Prop) (ban : Prop) := p=«rabbi-yochanan-b-napacha» ∧ pairs ∧ (pairs → ban)

theorem nonredundancy (general : Prop) (pairs : Prop) (ban : Prop) : summaryRule «rabbi-shimon-b-lakish» general ban → (¬examples «rabbi-yochanan-b-napacha» pairs ban ↔ ¬pairs) := by
  unfold summaryRule examples at *
  grind

theorem independentSupport (general : Prop) (pairs : Prop) (ban : Prop) : summaryRule «rabbi-shimon-b-lakish» general ban ∨ examples «rabbi-yochanan-b-napacha» pairs ban → ban := by
  unfold summaryRule examples at *
  grind

end Talmud.AvianSpecificity
