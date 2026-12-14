import VerifiedTalmud.Catalog
/-! 10a:17–20. Like a sin offering it atones for a transgression. The flags mark slaughter not for its name and an offering brought for a transgression. The first flag marks blood sprinkled above the red line (the sin offering), the second a fixed time (the Paschal offering). The guilt offering has neither, so neither comparison holds. -/
namespace Talmud.GuiltOfferingNotForItsName
open Catalog

def paragraph17 : List String := ["רבי", "אליעזר", "אומר", "אף", "(את)", "האשם:", "תניא", "אומר", "ר'", "אליעזר", "חטאת", "באה", "על", "חטא", "ואשם", "בא", "על", "חטא", "מה", "חטאת", "שלא", "לשמה", "פסולה", "אף", "אשם", "שלא", "לשמו", "פסול"]
def paragraph18 : List String := ["אמר", "לו", "רבי", "יהושע", "לא", "אם", "אמרת", "בחטאת", "שכן", "דמה", "למעלה"]
def paragraph19 : List String := ["אמר", "לו", "רבי", "אליעזר", "פסח", "יוכיח", "שדמו", "למטה", "ושחטו", "שלא", "לשמו", "פסול"]
def paragraph20 : List String := ["אמר", "לו", "רבי", "יהושע", "מה", "לפסח", "שכן", "זמנו", "קבוע"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev unfitByEliezer (notForName forTransgression : Bool) := notForName && forTransgression
abbrev refutedByYehoshua (bloodAbove fixedTime : Bool) := bloodAbove || fixedTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 4 = ["אומר", "ר'", "אליעזר", "חטאת"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 28).take 5 = ["אמר", "לו", "רבי", "יהושע", "לא"]) else
  false

theorem textualCase (n t : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 8 = ["חטאת", "באה", "על", "חטא", "ואשם", "בא", "על", "חטא"]) ∧
    (unfitByEliezer n t = true ↔ (n = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases t <;> decide

theorem consequence (b f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 55).take 5 = ["מה", "לפסח", "שכן", "זמנו", "קבוע"]) ∧
    (refutedByYehoshua true f = true ∧ refutedByYehoshua b true = true ∧ refutedByYehoshua false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.GuiltOfferingNotForItsName
