import VerifiedTalmud.Catalog
/-! 13b:7. Distinguish David in the title from the anticipated figure and Isaiah in the book reference. Model exhaustion as necessary for arrival. Do not infer a date or a converse. -/
namespace Talmud.YoseisConditionForTheSonOfDavid
open Catalog

def words : List String := ["אלא", "דנסיבי", "קטנות", "דלאו", "בנות", "אולודי", "נינהו", "דא\"ר", "יוסי", "אין", "בן", "דוד", "בא", "עד", "שיכלו", "כל", "הנשמות", "שבגוף", "שנאמר", "(ישעיהו", "נז,", "טז)", "כי", "רוח", "מלפני", "יעטוף", "ונשמות", "אני", "עשיתי"]

abbrev consistent (arrived : Bool) (remaining : Nat) := arrived = true → remaining = 0
abbrev citation := («rabbi-yose-b-chalafta»,«king-david»,«isaiah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 1 = ["יוסי"]) else
  if p = «king-david» then decide ((words.drop 11).take 1 = ["דוד"]) else
  if p = «isaiah» then decide ((words.drop 19).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 7).take 11 = ["דא\"ר", "יוסי", "אין", "בן", "דוד", "בא", "עד", "שיכלו", "כל", "הנשמות", "שבגוף"] ∧
     (words.drop 18).take 4 = ["שנאמר", "(ישעיהו", "נז,", "טז)"]) ∧
    (citation = («rabbi-yose-b-chalafta»,«king-david»,«isaiah») ∧ «rabbi-yose-b-chalafta» ≠ «king-david» ∧ «king-david» ≠ «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 9).take 9 = ["אין", "בן", "דוד", "בא", "עד", "שיכלו", "כל", "הנשמות", "שבגוף"]) ∧
    ((¬ consistent true n ↔ 0 < n) ∧ consistent false n) := by
  refine ⟨by decide, ?_⟩
  simp [consistent]; omega

end Talmud.YoseisConditionForTheSonOfDavid
