import VerifiedTalmud.Catalog
/-! 82a:13. The first flag marks a gentile woman, the second that the act is in progress. He saw the act and recalled the law. One who has intercourse with a gentile woman, zealots strike him; with no gentile woman the law does not apply. -/
namespace Talmud.ZealotsStrikeHim
open Catalog

def words : List String := ["מה", "ראה", "אמר", "רב", "ראה", "מעשה", "ונזכר", "הלכה", "אמר", "לו", "אחי", "אבי", "אבא", "לא", "כך", "לימדתני", "ברדתך", "מהר", "סיני", "הבועל", "את", "כותית", "קנאין", "פוגעין", "בו", "אמר", "לו", "קריינא", "דאיגרתא", "איהו", "ליהוי", "פרוונקא"]

abbrev zealotsStrike (gentileWoman duringAct : Bool) : Bool := gentileWoman && duringAct

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["ראה", "מעשה", "ונזכר", "הלכה"]) ∧
    (zealotsStrike true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 19).take 6 = ["הבועל", "את", "כותית", "קנאין", "פוגעין", "בו"]) ∧
    (zealotsStrike false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ZealotsStrikeHim
