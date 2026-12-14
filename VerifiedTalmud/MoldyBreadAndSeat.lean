import VerifiedTalmud.Catalog
/-! 45b:2–4. A true flag marks leaven set aside as a seat. The first tanna is inferred to disagree for an olive-bulk. Rav Huna deletes the lenient teaching and Rav Yosef assigns the teachings to different tannaim. Either move removes the contradiction. -/
namespace Talmud.MoldyBreadAndSeat
open Catalog

def paragraph2 : List String := ["קשיין", "אהדדי", "אמר", "רב", "הונא", "סמי", "קילתא", "מקמי", "חמירתא"]
def paragraph3 : List String := ["רב", "יוסף", "אמר", "תנאי", "שקלת", "מעלמא", "תנאי", "היא", "דתניא", "הפת", "שעיפשה", "חייב", "לבער", "מפני", "שראוי", "לשוחקה", "ולחמע", "בה", "כמה", "עיסות", "אחרות"]
def paragraph4 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "במה", "דברים", "אמורים", "במקויימת", "לאכילה", "אבל", "כופת", "שאור", "שייחדה", "לישיבה", "בטלה", "מדאמר", "ר'", "שמעון", "בן", "אלעזר", "בטלה", "מכלל", "דתנא", "קמא", "סבר", "לא", "בטלה", "אלמא", "קסבר", "כל", "כזית", "אע\"ג", "דמבטל", "לא", "בטיל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustRemove (designated : Bool) := !designated
abbrev resolved (deleteLenient tannaim : Bool) := deleteLenient || tannaim

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 1 = ["יוסף"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 31).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 18).take 4 = ["הפת", "שעיפשה", "חייב", "לבער"] ∧
     (words.drop 41).take 5 = ["כופת", "שאור", "שייחדה", "לישיבה", "בטלה"]) ∧
    (mustRemove d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 5).take 4 = ["סמי", "קילתא", "מקמי", "חמירתא"] ∧
     (words.drop 15).take 2 = ["תנאי", "היא"]) ∧
    (resolved d t = false ↔ d = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.MoldyBreadAndSeat
