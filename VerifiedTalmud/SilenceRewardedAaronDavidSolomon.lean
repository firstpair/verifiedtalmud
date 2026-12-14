import VerifiedTalmud.Catalog
/-! 115b:13–14. The first flag marks silence, the second acceptance of the judgment. The first flag marks speaking, the second the right time; sometimes speech is rewarded. -/
namespace Talmud.SilenceRewardedAaronDavidSolomon
open Catalog

def paragraph13 : List String := ["דבר", "זה", "אמר", "הקב\"ה", "למשה", "ולא", "ידעו", "עד", "שמתו", "בני", "אהרן", "כיון", "שמתו", "בני", "אהרן", "אמר", "לו", "אהרן", "אחי", "לא", "מתו", "בניך", "אלא", "להקדיש", "שמו", "של", "הקב\"ה", "כיון", "שידע", "אהרן", "שבניו", "ידועי", "מקום", "הן", "שתק", "וקבל", "שכר", "שנאמר", "(ויקרא", "י,", "ג)", "וידום", "אהרן"]
def paragraph14 : List String := ["וכן", "בדוד", "הוא", "אומר", "(תהלים", "לז,", "ז)", "דום", "לה'", "והתחולל", "לו", "אע\"פ", "שמפיל", "לך", "חללים", "חללים", "את", "שתוק", "וכן", "בשלמה", "הוא", "אומר", "(קהלת", "ג,", "ז)", "עת", "לחשות", "ועת", "לדבר", "פעמים", "ששותק", "ומקבל", "שכר", "על", "השתיקה", "פעמים", "מדבר", "ומקבל", "שכר", "על", "הדבור"]

def words : List String := paragraph13 ++ paragraph14
abbrev rewardedForSilence (silent accepted : Bool) := silent && accepted
abbrev rewardedForSpeech (speaks timely : Bool) := speaks && timely

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 3 = ["הקב\"ה", "למשה", "ולא"]) else
  if p = «aaron» then decide ((words.drop 8).take 3 = ["שמתו", "בני", "אהרן"]) else
  if p = «king-david» then decide ((words.drop 43).take 3 = ["וכן", "בדוד", "הוא"]) else
  if p = «king-solomon» then decide ((words.drop 61).take 3 = ["וכן", "בשלמה", "הוא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 34).take 3 = ["שתק", "וקבל", "שכר"]) ∧
    (rewardedForSilence true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 68).take 4 = ["עת", "לחשות", "ועת", "לדבר"]) ∧
    (rewardedForSpeech true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SilenceRewardedAaronDavidSolomon
