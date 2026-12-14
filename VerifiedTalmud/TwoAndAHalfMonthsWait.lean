import VerifiedTalmud.Catalog
/-! 42a:16–17. Time is counted in half months: a wait of 5 and a birth 13 half months after remarriage add up to nine months from the first husband, while a birth at 14 (seven months) is the second husband’s. A woman who gives birth at seven months may do so in incomplete months, so a birth at six and a half months could also be the second husband’s; without that rule it could not. -/
namespace Talmud.TwoAndAHalfMonthsWait
open Catalog

def paragraph16 : List String := ["ותמתין", "שני", "חדשים", "ומחצה", "ותנשא", "דאי", "לשבעה", "ילדה", "האי", "בר", "שבעה", "לבתרא", "הוא", "ואי", "לשיתא", "ופלגא", "ילדה", "האי", "בר", "תשעה", "לקמא", "הוא", "דאי", "בר", "בתרא", "הוא", "בר", "שיתא", "ופלגא", "לא", "חיי"]
def paragraph17 : List String := ["א\"נ", "לשיתא", "ופלגא", "ילדה", "איכא", "למימר", "דבתרא", "הוא", "דאמר", "מר", "זוטרא", "אפילו", "למאן", "דאמר", "יולדת", "לט'", "אינה", "יולדת", "למקוטעין", "ילדה", "לז'", "יולדת", "למקוטעין"]

def words : List String := paragraph16 ++ paragraph17
abbrev firstHusbands (waitHalfMonths birthHalfMonths : Nat) : Prop := waitHalfMonths + birthHalfMonths = 18
abbrev viableForSecond (birthHalfMonths : Nat) (incompleteSeventh : Bool) : Prop := birthHalfMonths = 14 ∨ (incompleteSeventh = true ∧ birthHalfMonths = 13)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 40).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 0).take 5 = ["ותמתין", "שני", "חדשים", "ומחצה", "ותנשא"]) ∧
    (firstHusbands 5 13 ∧ ¬ firstHusbands 5 14) := by
  refine ⟨by decide, ?_⟩
  unfold firstHusbands
  omega

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 47).take 3 = ["אינה", "יולדת", "למקוטעין"]) ∧
    (viableForSecond 13 true ∧ ¬ viableForSecond 13 false) := by
  refine ⟨by decide, ?_⟩
  unfold viableForSecond
  decide

end Talmud.TwoAndAHalfMonthsWait
