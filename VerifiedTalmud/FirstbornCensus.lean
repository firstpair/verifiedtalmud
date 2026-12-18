import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstbornCensus
open Catalog

/- SOURCE: Bekhorot 4b:24.
MODELING: Use Pappa’s correction about sanctification of the firstborn in the wilderness. Model continuation beyond the counting as the only point at issue, following the English expansion of the truncated last clause. -/

def firstbornCensus (p : Person) (prior : Prop) (later : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (prior ∨ later)) ∨ (p=«rabbi-shimon-b-lakish» ∧ (prior))

def attribution24 : List String := ["מתקיף", "לה", "רב", "פפא", "ובמדבר", "לא", "קדשו", "והכתיב", "(במדבר", "ג,", "מ)", "פקוד", "כל", "בכור", "זכר", "לבני", "ישראל", "אלא", "אי", "איתמר", "הכי", "איתמר", "רבי", "יוחנן", "אמר", "קדשו", "ולא", "פסקו", "וריש", "לקיש", "אמר", "קדשו"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution24.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  false

theorem contrast (prior : Prop) (later : Prop) : (participant «rav-pappa» = true) ∧
    (firstbornCensus «rabbi-yochanan-b-napacha» prior later ∧ ¬firstbornCensus «rabbi-shimon-b-lakish» prior later ↔ later ∧ ¬prior) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold firstbornCensus; grind

theorem intersection (prior : Prop) (later : Prop) : (participant «rav-pappa» = true) ∧
    (prior → firstbornCensus «rabbi-yochanan-b-napacha» prior later ∧ firstbornCensus «rabbi-shimon-b-lakish» prior later) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold firstbornCensus; grind

end Talmud.FirstbornCensus
