import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RationaleExtension
open Catalog

/- SOURCE: Yevamot 23a:13–14.
MODELING: Compare the proposed narrow seven-nation reading with extension by Shimon’s rationale, using the latter as an additional ground only. -/

def wide (p : Person) (seven : Prop) (rationale : Prop) (excluded : Prop) := p=«shimon-bar-yochai» ∧ (excluded ↔ seven ∨ rationale)

def limited (seven : Prop) (excluded : Prop) := excluded ↔ seven

def attribution14 : List String := ["הניחא", "לרבי", "שמעון", "דדריש", "טעמא", "דקרא", "אלא", "לרבנן", "מנא", "להו", "מאן", "תנא", "דפליג", "עליה", "דרבי", "יוסי", "ברבי", "יהודה", "רבי", "שמעון", "היא:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((attribution14.drop 14).take 4 = ["דרבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem exactExtension (seven : Prop) (rationale : Prop) (excluded : Prop) : (participant «rabbi-yose-b-yehudah» = true) ∧
    (wide «shimon-bar-yochai» seven rationale excluded → (¬limited seven excluded ↔ ¬seven ∧ rationale)) := by
  refine ⟨by decide, ?_⟩
  unfold wide limited at *
  grind

theorem sharedEvidence (seven : Prop) (rationale : Prop) (excluded : Prop) : (participant «rabbi-yose-b-yehudah» = true) ∧
    (seven → (wide «shimon-bar-yochai» seven rationale excluded ↔ limited seven excluded) ∧ (wide «shimon-bar-yochai» seven rationale excluded ↔ excluded)) := by
  refine ⟨by decide, ?_⟩
  unfold wide limited at *
  grind

end Talmud.RationaleExtension
