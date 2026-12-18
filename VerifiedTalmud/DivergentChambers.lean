import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DivergentChambers
open Catalog

/- SOURCE: Niddah 27a:9–11.
MODELING: Compare Rabbi Meir's answers about impurity of the two rooms with his colleagues' proposed transfer of the outer finding. Stability here means transfer in that direction. -/

def answers (p : Person) (inner : Prop) (outer : Prop) := p=«rabbi-meir» ∧ inner ∧ ¬outer

def argument (inner : Prop) (outer : Prop) (stable : Prop) := stable → (¬outer → ¬inner)

def attribution9 : List String := ["שליא", "בבית", "הבית", "טמא", "תנו", "רבנן", "שליא", "בבית", "הבית", "טמא", "לא", "שהשליא", "ולד", "אלא", "שאין", "שליא", "שאין", "ולד", "עמה", "דברי", "רבי", "מאיר", "רבי", "יוסי", "ורבי", "יהודה", "ורבי", "שמעון", "מטהרין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution9.drop 22).take 2 = ["רבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution9.drop 24).take 2 = ["ורבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 26).take 2 = ["ורבי", "שמעון"]) else
  false

theorem requiredChange (inner : Prop) (outer : Prop) (stable : Prop) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (answers «rabbi-meir» inner outer → (argument inner outer stable ↔ ¬stable)) := by
  refine ⟨by decide, ?_⟩
  unfold answers argument at *
  grind

theorem forceOfAnalogy (inner : Prop) (outer : Prop) (stable : Prop) : (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (argument inner outer stable → stable → ¬outer → ¬inner ∧ ¬answers «rabbi-meir» inner outer) := by
  refine ⟨by decide, ?_⟩
  unfold answers argument at *
  grind

end Talmud.DivergentChambers
