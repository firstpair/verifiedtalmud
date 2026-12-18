import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShezuriScopeReading
open Catalog

/- SOURCE: Menachot 30b:6.
MODELING: Ulla’s transmitted generalization about Shimon Shezuri. Compare two candidate teachings without deciding which later example prompted the report. -/

def single (here : Prop) (followHere : Prop) := here → followHere

def general (p : Person) (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) := p=«rabbi-shimon-shezuri» ∧ (here → followHere) ∧ (elsewhere → followThere)

def attribution6 : List String := ["אמר", "רבין", "בר", "חיננא", "אמר", "עולא", "א\"ר", "חנינא", "הלכה", "כר\"ש", "שזורי", "ולא", "עוד", "אלא", "כל", "מקום", "ששנה", "ר\"ש", "שזורי", "הלכה", "כמותו"]

def participant (p : Person) : Bool :=
  if p = «ravin-b-hinnana» then decide ((attribution6.drop 1).take 3 = ["רבין", "בר", "חיננא"]) else
  if p = «ulla» then decide ((attribution6.drop 5).take 1 = ["עולא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution6.drop 7).take 2 = ["חנינא", "הלכה"]) else
  false

theorem localAgreement (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) : (participant «ravin-b-hinnana» = true ∧
     participant «ulla» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (here → followHere → (¬general «rabbi-shimon-shezuri» here elsewhere followHere followThere ↔ elsewhere ∧ ¬followThere)) := by
  refine ⟨by decide, ?_⟩
  unfold general at *
  grind

theorem difference (here : Prop) (elsewhere : Prop) (followHere : Prop) (followThere : Prop) : (participant «ravin-b-hinnana» = true ∧
     participant «ulla» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (single here followHere ∧ ¬general «rabbi-shimon-shezuri» here elsewhere followHere followThere ↔ single here followHere ∧ elsewhere ∧ ¬followThere) := by
  refine ⟨by decide, ?_⟩
  unfold single general at *
  grind

end Talmud.ShezuriScopeReading
