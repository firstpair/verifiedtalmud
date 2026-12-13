import VerifiedTalmud.Catalog

namespace Talmud.FirstbornCensus
open Catalog

/- SOURCE: Bekhorot 4b:24.
MODELING: Use Pappa’s correction about sanctification of the firstborn in the wilderness. Model continuation beyond the counting as the only point at issue, following the English expansion of the truncated last clause. -/

def firstbornCensus (p : Person) (prior : Prop) (later : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (prior ∨ later)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (prior))

theorem contrast (prior : Prop) (later : Prop) : firstbornCensus «rabbi-yochanan-b-napacha» prior later ∧ ¬firstbornCensus «rabbi-shimon-b-lakish» prior later ↔ later ∧ ¬prior := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold firstbornCensus; grind

theorem intersection (prior : Prop) (later : Prop) : prior → firstbornCensus «rabbi-yochanan-b-napacha» prior later ∧ firstbornCensus «rabbi-shimon-b-lakish» prior later := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold firstbornCensus; grind

end Talmud.FirstbornCensus
