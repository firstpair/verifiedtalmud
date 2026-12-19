import VerifiedTalmud.Catalog
/-! 103a:6. The reference is to a barley meal offering. Ḥizkiyya’s account preserves the opening commitment. Test what it adds in the absence of a clarification. Rabbi Yoḥanan allows the explanation that the speaker would have vowed correctly if informed. For the disputed wording this agrees with retaining the opening words only in the clarified case. -/
namespace Talmud.AVowAndItsOwnQualification
open Catalog

def words : List String := ["גמ׳", "אמאי", "נדר", "ופתחו", "עמו", "הוא"]

def context103ap7 : List String := ["אמר", "חזקיה", "הא", "מני", "בית", "שמאי", "היא", "דאמרי", "תפוס", "לשון", "ראשון", "דתנן", "הריני", "נזיר", "מן", "הגרוגרות", "ומן", "הדבילה", "בית", "שמאי", "אומרים", "נזיר", "ובית", "הלל", "אומרים", "אינו", "נזיר"]
def context103ap8 : List String := ["ר'", "יוחנן", "אמר", "אפילו", "תימא", "בית", "הלל", "באומר", "אילו", "הייתי", "יודע", "שאין", "נודרין", "כך", "לא", "הייתי", "נודר", "כך", "אלא", "כך"]
def context103ap4 : List String := ["מתני׳", "האומר", "הרי", "עלי", "מנחה", "מן", "השעורים", "יביא", "מן", "החטים", "קמח", "יביא", "סולת", "בלא", "שמן", "ובלא", "לבונה", "יביא", "שמן", "ולבונה"]
def obliges (initial qualification first clarification : Bool) :=
  initial && (!qualification || first || clarification)
def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((context103ap7.drop 0).take 2 = ["אמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context103ap8.drop 0).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (vow qualifier : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 1).take 5 = ["אמאי", "נדר", "ופתחו", "עמו", "הוא"]) ∧
    (((context103ap4.drop 4).take 6 = ["מנחה", "מן", "השעורים", "יביא", "מן", "החטים"] ∧ (context103ap7.drop 8).take 3 = ["תפוס", "לשון", "ראשון"]) ∧ (obliges vow qualifier true false ≠ obliges vow qualifier false false ↔ vow = true ∧ qualifier = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vow <;> cases qualifier <;> decide

theorem consequence (explained : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["נדר", "ופתחו", "עמו", "הוא"]) ∧
    (((context103ap4.drop 4).take 6 = ["מנחה", "מן", "השעורים", "יביא", "מן", "החטים"] ∧ (context103ap8.drop 8).take 12 = ["אילו", "הייתי", "יודע", "שאין", "נודרין", "כך", "לא", "הייתי", "נודר", "כך", "אלא", "כך"]) ∧ (obliges true true false explained = obliges true true true false ↔ explained = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases explained <;> decide

end Talmud.AVowAndItsOwnQualification
