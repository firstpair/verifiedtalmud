import VerifiedTalmud.Catalog
/-! 33b:7–8. The first flag records joint observation. The second selects the view of Rabbi Yehoshua ben Korḥa. The Gemara suggests the clause may follow Rabbi Yehoshua ben Korḥa. -/
namespace Talmud.DeliveryWitnessesCombine
open Catalog

def paragraph7 : List String := ["אמר", "רב", "אשי", "אי", "בעדי", "כתיבה", "הכי", "נמי", "הכא", "במאי", "עסקינן", "בעדי", "הולכה"]
def paragraph8 : List String := ["הכי", "נמי", "מיסתברא", "דקתני", "סיפא", "אמר", "לזה", "בפני", "עצמו", "ולזה", "בפני", "עצמו", "יכול", "לבטל", "זה", "שלא", "בפני", "זה", "אי", "אמרת", "בשלמא", "בעדי", "הולכה", "שפיר", "אלא", "אי", "אמרת", "בעדי", "כתיבה", "מי", "מצטרפי", "הא", "אמר", "מר", "אין", "עדותן", "מצטרפת", "עד", "שיראו", "שניהם", "כאחד", "דלמא", "כר'", "יהושע", "בן", "קרחה", "סבירא", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev combines (sawTogether korha : Bool) := sawTogether || korha

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 56).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 3).take 10 = ["אי", "בעדי", "כתיבה", "הכי", "נמי", "הכא", "במאי", "עסקינן", "בעדי", "הולכה"]) ∧
    (combines true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 47).take 7 = ["אין", "עדותן", "מצטרפת", "עד", "שיראו", "שניהם", "כאחד"]) ∧
    (combines false k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DeliveryWitnessesCombine
