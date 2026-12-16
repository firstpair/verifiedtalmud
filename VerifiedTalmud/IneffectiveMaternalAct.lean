import VerifiedTalmud.Catalog
/-! 85b:6. The suggestion treats recognition as an act as sufficient for maternal permission too. The answer withholds efficacy for the offspring of a tereifa even when the maternal act counts for another rule. -/
namespace Talmud.IneffectiveMaternalAct
open Catalog

def words : List String := ["כיון", "דאמור", "רבנן", "שחיטת", "אמו", "מטהרתו", "תהני", "ליה", "שחיטת", "אמו", "ולא", "ליבעי", "שחיטה", "קמ\"ל"]

abbrev needs588 (counts effective : Bool) := !(counts && effective)

theorem textualCase  :
    ((words.drop 6).take 7 = ["תהני", "ליה", "שחיטת", "אמו", "ולא", "ליבעי", "שחיטה"]) ∧
    (needs588 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 13).take 1 = ["קמ\"ל"]) ∧
    (needs588 c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IneffectiveMaternalAct
