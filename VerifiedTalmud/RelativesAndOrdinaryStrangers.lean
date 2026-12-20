import VerifiedTalmud.Catalog
/-! 48a:10. After Rabbi Yishmael’s discussion of which dead are meant, take the ordinary priest’s kin exception as the only ordinary permission in this comparison. Removing the exception adds no permission for a stranger. Keep the explicit burial exception outside the scope of the inference about ordinary strangers. A nazirite still has no ordinary kin permission. -/
namespace Talmud.RelativesAndOrdinaryStrangers
open Catalog

def words : List String := ["או", "אינו", "מיטמא", "לאביו", "ולאמו", "אבל", "יטמא", "לשאר", "מתים", "אמרת", "ק\"ו", "ומה", "כהן", "הדיוט", "שמיטמא", "לקרובין", "אינו", "מיטמא", "לשאר", "מתים", "נזיר", "שאינו", "מיטמא", "לקרובין", "אינו", "דין", "שלא", "יטמא", "לשאר", "מתי'"]
def context48ap6 : List String := ["שומע", "אני", "אפי'", "נפש", "בהמה", "במשמע", "כענין", "שנאמר", "(ויקרא", "כד,", "יח)", "מכה", "נפש", "בהמה", "ת\"ל", "על", "נפש", "מת", "לא", "יבא", "בנפש", "אדם", "הכתוב", "מדבר", "ר'", "ישמעאל", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "לא", "יבא", "בנפשות", "המטמאות", "בביאה", "הכתוב", "מדבר"]
def context48ap7 : List String := ["לאביו", "ולאמו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]
def context48ap9 : List String := ["לא", "אם", "אמרת", "בכ\"ג", "שכן", "אינו", "מביא", "קרבן", "על", "טומאתו", "תאמר", "בנזיר", "שמביא", "קרבן", "על", "טומאתו", "הואיל", "ומביא", "קרבן", "על", "טומאתו", "לא", "יטמא", "למת", "מצוה", "ת\"ל", "לאביו", "ולאמו", "לא", "יטמא", "אבל", "מיטמא", "למת", "מצוה"]


def ordinary (kin permittedKin : Bool) := kin && permittedKin
def exception (unattended usual : Bool) := unattended || usual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context48ap6.drop 25).take 4 = ["ישמעאל", "אומר", "אינו", "צריך"]) else
  false

theorem inference (p k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 8 = ["כהן", "הדיוט", "שמיטמא", "לקרובין", "אינו", "מיטמא", "לשאר", "מתים"]) ∧
    (ordinary false p = false ∧ (ordinary k true ≠ ordinary k false ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

theorem special (u k : Bool) :
    ((context48ap7.drop 0).take 9 = ["לאביו", "ולאמו", "אינו", "מיטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"] ∧
     (context48ap9.drop 10).take 6 = ["תאמר", "בנזיר", "שמביא", "קרבן", "על", "טומאתו"] ∧
     (words.drop 20).take 4 = ["נזיר", "שאינו", "מיטמא", "לקרובין"]) ∧
    (exception u (ordinary k false) = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

end Talmud.RelativesAndOrdinaryStrangers
