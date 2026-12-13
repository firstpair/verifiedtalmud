import VerifiedTalmud.Catalog
/-! 116b:9. In the exchange reported by Rav Ḥisda in Mar Ukva’s name, Rav Ashi distinguishes moving the hide and doing work on it. Agreement on movement alone leaves the work question open. The revised analogy to Rabbi Yishmael concerns accompanying an item when it is moved. With that permission fixed, both permissions hold together only if work is independently permitted. -/
namespace Talmud.ScrollCaseAndPaschalHide
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "מאי", "אהדרו", "ליה", "חברייא", "לרבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "הכי", "קאמרי", "ליה", "אם", "מצילין", "תיק", "הספר", "עם", "הספר", "לא", "נפשיט", "את", "הפסח", "מעורו", "מי", "דמי", "התם", "טלטול", "הכא", "מלאכה", "אמר", "רב", "אשי", "בתרתי", "פליגי", "פליגי", "בטלטול", "ופליגי", "במלאכה", "והכי", "קאמרי", "ליה", "אם", "מצילין", "תיק", "הספר", "עם", "הספר", "לא", "נטלטל", "עור", "אגב", "בשר"]

def questions (move labor : Bool) : Bool × Bool := (move, labor)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 4).take 2 = ["מר", "עוקבא"]) else
  if p = «rav-ashi» then decide ((words.drop 39).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 10).take 8 = ["לרבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 34).take 4 = ["התם", "טלטול", "הכא", "מלאכה"] ∧
     (words.drop 41).take 6 = ["בתרתי", "פליגי", "פליגי", "בטלטול", "ופליגי", "במלאכה"]) ∧
    ((questions m false).1 = (questions m true).1 ∧ questions m false ≠ questions m true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 50).take 11 = ["אם", "מצילין", "תיק", "הספר", "עם", "הספר", "לא", "נטלטל", "עור", "אגב", "בשר"]) ∧
    (questions true l = (true,true) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ScrollCaseAndPaschalHide
