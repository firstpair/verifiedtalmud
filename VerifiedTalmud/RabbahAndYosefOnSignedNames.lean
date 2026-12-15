import VerifiedTalmud.Catalog
/-! 36a:5–6. Rabbah explains it according to Rabbi Elazar (the Tanna, left unnamed), for whom delivery witnesses effect the divorce: the Sages added signing witnesses in case the others die or travel. The flag marks the view of Rabbi Meir. Rav Yosef says it can follow even Rabbi Meir: the ordinance is that witnesses spell out their names in the bill of divorce. The flag marks the view of Rabbi Meir. -/
namespace Talmud.RabbahAndYosefOnSignedNames
open Catalog

def paragraph5 : List String := ["אמר", "רבה", "לא", "צריכא", "לרבי", "אלעזר", "דאמר", "עדי", "מסירה", "כרתי", "תקינו", "רבנן", "עדי", "חתימה", "מפני", "תיקון", "העולם", "דזמנין", "דמייתי", "סהדי", "אי", "נמי", "זימנין", "דאזלי", "למדינת", "הים"]
def paragraph6 : List String := ["רב", "יוסף", "אמר", "אפי'", "תימא", "לר'", "מאיר", "התקינו", "שיהא", "עדים", "מפרשין", "שמותיהן", "בגיטין", "מפני", "תיקון", "העולם"]

def words : List String := paragraph5 ++ paragraph6
abbrev explains (p : Person) (followsMeir : Bool) : Bool := if p = «rav-yosef-b-chiyya» then followsMeir else if p = «rabbah-b-nachmani» then !followsMeir else false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 31).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 7 = ["תקינו", "רבנן", "עדי", "חתימה", "מפני", "תיקון", "העולם"]) ∧
    (explains «rabbah-b-nachmani» m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 10 = ["אפי'", "תימא", "לר'", "מאיר", "התקינו", "שיהא", "עדים", "מפרשין", "שמותיהן", "בגיטין"]) ∧
    (explains «rav-yosef-b-chiyya» m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RabbahAndYosefOnSignedNames
