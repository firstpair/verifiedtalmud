import VerifiedTalmud.Catalog
/-! 50a:15–16. The first flag takes the rule as the Sages’ care for orphans, the second marks minor heirs. On that reason the creditor collects only inferior land from minors, not from adults. The lender did not lock the door by lending, so the rule covers adult heirs too. -/
namespace Talmud.OrphansMinorOrAdultInferiorLand
open Catalog

def paragraph15 : List String := ["אין", "נפרעין", "מנכסי", "יתומין", "אלא", "מן", "הזיבורית:", "בעי", "רב", "אחדבוי", "בר", "אמי", "יתומים", "שאמרו", "קטנים", "או", "אפילו", "גדולים", "תקנתא", "היא", "דעבוד", "רבנן", "גבי", "יתמי", "לקטנים", "עבוד", "רבנן", "לגדולים", "לא", "עבוד", "רבנן"]
def paragraph16 : List String := ["או", "דלמא", "משום", "דלא", "מסיק", "אדעתא", "דמלוה", "דמית", "לוה", "ונפלי", "נכסי", "קמי", "יתמי", "דהוה", "ליה", "נועל", "דלת", "הלכך", "אפילו", "גדולים", "נמי"]

def words : List String := paragraph15 ++ paragraph16
abbrev inferiorOnly (careForMinors heirsMinors : Bool) : Bool := !careForMinors || heirsMinors

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 7).take 5 = ["בעי", "רב", "אחדבוי", "בר", "אמי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 14).take 4 = ["קטנים", "או", "אפילו", "גדולים"]) ∧
    (inferiorOnly true false = false ∧ inferiorOnly true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 48).take 4 = ["הלכך", "אפילו", "גדולים", "נמי"]) ∧
    (inferiorOnly false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OrphansMinorOrAdultInferiorLand
