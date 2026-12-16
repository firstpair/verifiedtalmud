import VerifiedTalmud.Catalog
/-! 83b:5–6. The first inference excludes the husband from the people mentioned in the vow. The second includes him. The pair records support from him and access to gifts for the poor in the case discussed. Ulla explains the gifts as an additional source when she qualifies. His reading leaves support by the husband available independently. -/
namespace Talmud.TwoReadingsOfProvisionAfterTheVow
open Catalog

def paragraph5 : List String := ["גמ׳", "אלמא", "אפשר", "דמתזנה", "מדיליה", "מכלל", "דבעל", "לאו", "בכלל", "בריות", "הוא", "אימא", "סיפא", "יכולה", "ליהנות", "בלקט", "שכחה", "ופאה", "אבל", "מדבעל", "לא", "אכלה", "אלמא", "בעל", "בכלל", "בריות", "הוא"]
def paragraph6 : List String := ["אמר", "עולא", "לעולם", "לאו", "בכלל", "בריות", "הוא", "ועוד", "אין", "יכול", "להפר", "מפני", "שיכולה", "ליהנות", "בלקט", "שכחה", "ופאה"]

def words : List String := paragraph5 ++ paragraph6
abbrev sustenance127 (includesHusband poor : Bool) := (!includesHusband,poor)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 28).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 5).take 6 = ["מכלל", "דבעל", "לאו", "בכלל", "בריות", "הוא"] ∧
     (words.drop 22).take 5 = ["אלמא", "בעל", "בכלל", "בריות", "הוא"]) ∧
    (sustenance127 false true = (true,true) ∧ sustenance127 true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 27).take 7 = ["אמר", "עולא", "לעולם", "לאו", "בכלל", "בריות", "הוא"] ∧
     (words.drop 34).take 10 = ["ועוד", "אין", "יכול", "להפר", "מפני", "שיכולה", "ליהנות", "בלקט", "שכחה", "ופאה"]) ∧
    ((sustenance127 false p).1 = true ∧ (sustenance127 false p).2 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoReadingsOfProvisionAfterTheVow
