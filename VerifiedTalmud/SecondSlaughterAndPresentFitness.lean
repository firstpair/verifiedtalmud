import VerifiedTalmud.Catalog
/-! 81a:6. In Rava’s question about Rabbi Shimon, record a prohibition and karet for outside slaughter separately. Assume future fitness. Only a present disqualification gives a prohibition alone. Test Rav Hamnuna’s account under the assumption that no other defect bars the second animal. If the first does not count toward the same-day bar, the second is fit now, forcing karet in this objection. -/
namespace Talmud.SecondSlaughterAndPresentFitness
open Catalog

def words : List String := ["וקשיא", "לן", "קדשים", "בחוץ", "שני", "בלא", "תעשה", "קמא", "מיקטל", "קטל", "שני", "מקבל", "בפנים", "הוא", "כרת", "נמי", "ליחייב"]

def context81ap4 : List String := ["אמר", "רב", "המנונא", "אומר", "היה", "רבי", "שמעון", "אין", "אותו", "ואת", "בנו", "נוהג", "בקדשים", "מאי", "טעמא", "כיון", "דאמר", "רבי", "שמעון", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "שחיטת", "קדשים", "נמי", "שחיטה", "שאינה", "ראויה", "היא"]
def context81ap5 : List String := ["מתיב", "רבא", "אותו", "ואת", "בנו", "קדשים", "בחוץ", "ר'", "שמעון", "אומר", "שני", "בלא", "תעשה", "שהיה", "רבי", "שמעון", "אומר", "כל", "הראוי", "לבא", "לאחר", "זמן", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת", "וחכמים", "אומרים", "כל", "שאין", "בו", "כרת", "אינו", "בלא", "תעשה"]
def outdoor (fitNow fitLater : Bool) := (fitNow || fitLater, fitNow)
def second (firstCounts : Bool) := outdoor (!firstCounts) true
def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-(ii)» then decide ((context81ap4.drop 1).take 2 = ["רב", "המנונא"]) else
  if p = «rava» then decide ((context81ap5.drop 0).take 2 = ["מתיב", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((context81ap5.drop 7).take 3 = ["ר'", "שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 5 = ["קדשים", "בחוץ", "שני", "בלא", "תעשה"]) ∧
    (((context81ap5.drop 17).take 12 = ["כל", "הראוי", "לבא", "לאחר", "זמן", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת"]) ∧ (outdoor false true = (true,false) ∧ outdoor true true = (true,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first : Bool) :
    (inPassage «rav-hamnuna-(ii)» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 10 = ["קמא", "מיקטל", "קטל", "שני", "מקבל", "בפנים", "הוא", "כרת", "נמי", "ליחייב"]) ∧
    (((context81ap5.drop 17).take 12 = ["כל", "הראוי", "לבא", "לאחר", "זמן", "הרי", "הוא", "בלא", "תעשה", "ואין", "בו", "כרת"]) ∧ ((second first).2 = true ↔ first = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.SecondSlaughterAndPresentFitness
