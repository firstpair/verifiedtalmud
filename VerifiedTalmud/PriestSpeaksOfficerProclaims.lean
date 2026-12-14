import VerifiedTalmud.Catalog
/-! 43a:9–10. Only the added verse; the first verse reports the words of the priest anointed for war, which the officer proclaims. Three arrangements are taught and Abaye divides the passage into three parts. -/
namespace Talmud.PriestSpeaksOfficerProclaims
open Catalog

def paragraph9 : List String := ["גמ׳", "תנו", "רבנן", "ודברו", "השוטרים", "יכול", "דברים", "של", "עצמן", "כשהוא", "אומר", "(דברים", "כ,", "ח)", "ויספו", "השוטרים", "הרי", "דברים", "של", "עצמן", "אמור", "הא", "מה", "אני", "מקיים", "ודברו", "השוטרים", "בדברי", "משוח", "מלחמה", "הכתוב", "מדבר", "הא", "כיצד", "כהן", "מדבר", "ושוטר", "משמיע"]
def paragraph10 : List String := ["תני", "חדא", "כהן", "מדבר", "ושוטר", "משמיע", "ותניא", "אידך", "כהן", "מדבר", "וכהן", "משמיע", "ותניא", "אידך", "שוטר", "מדבר", "ושוטר", "משמיע", "אמר", "אביי", "הא", "כיצד", "מונגש", "ועד", "ודברו", "כהן", "מדבר", "וכהן", "משמיע", "מודברו", "עד", "ויספו", "כהן", "מדבר", "ושוטר", "משמיע", "מויספו", "ואילך", "שוטר", "מדבר", "ושוטר", "משמיע"]

def words : List String := paragraph9 ++ paragraph10
abbrev officersOwnWords (firstVerse addedVerse : Bool) := addedVerse && !firstVerse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 56).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["ויספו", "השוטרים", "הרי", "דברים", "של", "עצמן", "אמור"]) ∧
    (officersOwnWords false a = a ∧ officersOwnWords true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (baraitot parts : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 4 = ["כהן", "מדבר", "ושוטר", "משמיע"] ∧
     (words.drop 46).take 4 = ["כהן", "מדבר", "וכהן", "משמיע"] ∧
     (words.drop 52).take 4 = ["שוטר", "מדבר", "ושוטר", "משמיע"]) ∧
    (baraitot = 3 → parts = 3 → baraitot = parts) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestSpeaksOfficerProclaims
