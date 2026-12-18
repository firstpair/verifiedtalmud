import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 22a:5–6. The first flag marks reading Scripture, the second learning Mishna. Once a man sins and repeats it, it seems permitted to him; Rabbi Yitzḥak reads the verse as about those who repeat halakhot without their reasons. -/
namespace Talmud.ReadButDidNotLearn
open Catalog

def paragraph5 : List String := ["קרא", "ולא", "שנה", "הרי", "זה", "בור", "לא", "קרא", "ולא", "שנה", "עליו", "הכתוב", "אומר", "(ירמיהו", "לא,", "כז)", "וזרעתי", "את", "בית", "ישראל", "ואת", "בית", "יהודה", "זרע", "אדם", "וזרע", "בהמה"]
def paragraph6 : List String := ["(משלי", "כד,", "כא)", "ירא", "את", "ה'", "בני", "ומלך", "ועם", "שונים", "אל", "תתערב", "אמר", "רבי", "יצחק", "אלו", "ששונים", "הלכות", "פשיטא", "מהו", "דתימא", "שונין", "בחטא", "וכדרב", "הונא", "דאמר", "רב", "הונא", "כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6
abbrev boor (read learned : Bool) := read && !learned
abbrev seemsPermitted (sinned repeated : Bool) := sinned && repeated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 39).take 3 = ["אמר", "רבי", "יצחק"]) else
  if p = «rav-huna» then decide ((words.drop 52).take 3 = ["דאמר", "רב", "הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph5.drop 13).take 3 = ["(ירמיהו", "לא,", "כז)"]) else
  false

theorem textualCase (l : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["קרא", "ולא", "שנה", "הרי", "זה", "בור"]) ∧
    (boor true l = !l)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 55).take 8 = ["כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו"]) ∧
    (seemsPermitted true true = true ∧ seemsPermitted true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadButDidNotLearn
