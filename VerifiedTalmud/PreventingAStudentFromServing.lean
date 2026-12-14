import VerifiedTalmud.Catalog
/-! 96a:6. The flags mark that service is withheld and Rav Naḥman bar Yitzḥak’s addition; the number counts what the student loses. Rabbi Yoḥanan: it is as if he withheld kindness. He also removes the fear of Heaven from him, a second loss; a teacher who lets him serve takes nothing. -/
namespace Talmud.PreventingAStudentFromServing
open Catalog

def words : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "כל", "המונע", "תלמידו", "מלשמשו", "כאילו", "מונע", "ממנו", "חסד", "שנא'", "(איוב", "ו,", "יד)", "למס", "מרעהו", "חסד", "רב", "נחמן", "בר", "יצחק", "אומר", "אף", "פורק", "ממנו", "יראת", "שמים", "שנאמר", "(איוב", "ו,", "יד)", "ויראת", "שדי", "יעזוב"]

abbrev losses (withholdsService nahmansView : Bool) : Nat := (if withholdsService then 1 else 0) + (if withholdsService && nahmansView then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 5 = ["אמר", "ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 23).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 12).take 4 = ["כאילו", "מונע", "ממנו", "חסד"]) ∧
    (losses true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 5 = ["אף", "פורק", "ממנו", "יראת", "שמים"]) ∧
    (losses true true = 2 ∧ losses false false = 0 ∧ losses false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreventingAStudentFromServing
