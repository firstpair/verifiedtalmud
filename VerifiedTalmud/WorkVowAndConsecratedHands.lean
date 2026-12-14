import VerifiedTalmud.Catalog
/-! 63a:5–6. The first flag marks Rabbi Akiva’s view, the second that she may produce more than she owes. Rav Huna son of Rav Yehoshua explains that she dedicates her hands, which exist, rather than work not yet done. -/
namespace Talmud.WorkVowAndConsecratedHands
open Catalog

def paragraph5 : List String := ["ונחשוב", "נמי", "רבי", "עקיבא", "דתניא", "קונם", "שאני", "עושה", "לפיך", "אין", "צריך", "להפר"]
def paragraph6 : List String := ["רבי", "עקיבא", "אומר", "יפר", "שמא", "תעדיף", "עליו", "יתר", "מן", "הראוי", "לו", "האיתמר", "עלה", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "באומרת", "יקדשו", "ידי", "לעושיהם", "וידים", "איתנהו", "בעולם"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsNullifying (akiva mayExceed : Bool) := akiva && mayExceed
abbrev existsNow (dedicatesHands dedicatesFutureWork : Bool) := dedicatesHands && !dedicatesFutureWork

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["רבי", "עקיבא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 27).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 5).take 7 = ["קונם", "שאני", "עושה", "לפיך", "אין", "צריך", "להפר"]) ∧
    (needsNullifying false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 15).take 8 = ["יפר", "שמא", "תעדיף", "עליו", "יתר", "מן", "הראוי", "לו"] ∧
     (words.drop 32).take 6 = ["יקדשו", "ידי", "לעושיהם", "וידים", "איתנהו", "בעולם"]) ∧
    (needsNullifying true true = true ∧ existsNow true false = true ∧ existsNow false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkVowAndConsecratedHands
