import VerifiedTalmud.Catalog
/-! 11a:1–2. The canopy, due to Ulla. Wants him for work. -/
namespace Talmud.UntilTheCanopy
open Catalog

def paragraph1 : List String := ["עד", "שתכנס", "לחופה", "משום", "דעולא"]
def paragraph2 : List String := ["ובן", "בג", "בג", "סימפון", "בעבדים", "לית", "ליה", "אי", "מומין", "שבגלוי", "הוא", "הא", "קא", "חזי", "ליה", "אי", "משום", "מומין", "שבסתר", "מאי", "נפקא", "ליה", "מיניה", "למלאכה", "קא", "בעי", "ליה", "לא", "איכפת", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev untilCanopy3992 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 2 = ["משום", "דעולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["עד", "שתכנס", "לחופה"]) ∧
    (untilCanopy3992 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 28).take 7 = ["למלאכה", "קא", "בעי", "ליה", "לא", "איכפת", "ליה"]) ∧
    (untilCanopy3992 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilTheCanopy
