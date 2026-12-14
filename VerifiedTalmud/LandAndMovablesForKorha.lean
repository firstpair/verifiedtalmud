import VerifiedTalmud.Catalog
/-! 30b:14. The first flag selects Ulla’s version, the second says the claim is to land. On Ulla’s version the halakha follows Rabbi Yehoshua ben Korḥa for land and movables alike. For land yes, for movables no: on that version the answer is the land flag. -/
namespace Talmud.LandAndMovablesForKorha
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "אנא", "אמינא", "משמיה", "דעולא", "הלכה", "כרבי", "יהושע", "בן", "קרחה", "בין", "בקרקעות", "בין", "במטלטלין", "ורבנן", "דאתו", "ממחוזא", "אמרי", "אמר", "ר'", "זירא", "משמיה", "דרב", "בקרקעות", "אין", "אבל", "לא", "במטלטלין"]

abbrev followsKorha (ullaVersion land : Bool) : Bool := ullaVersion || land

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «ulla» then decide ((words.drop 6).take 1 = ["דעולא"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 9).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 24).take 1 = ["דרב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 4 = ["בין", "בקרקעות", "בין", "במטלטלין"]) ∧
    (followsKorha true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["בקרקעות", "אין", "אבל", "לא", "במטלטלין"]) ∧
    (followsKorha false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LandAndMovablesForKorha
