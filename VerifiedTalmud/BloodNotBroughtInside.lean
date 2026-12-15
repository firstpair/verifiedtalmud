import VerifiedTalmud.Catalog
/-! 101a:13. That its blood had been brought into the inner sanctuary, which would require burning; the flags mark blood brought inside and impurity. The opinions ר"י and ר"ש are left unnamed; Moses and Aaron are known only from the verses. The blood was not brought inside; for them the offering was burned because it became impure, so the burning is explained by impurity alone. -/
namespace Talmud.BloodNotBroughtInside
open Catalog

def words : List String := ["ור\"י", "ור\"ש", "היכי", "מתרצי", "להו", "הכי", "מתרצי", "להו", "(ויקרא", "י,", "יז)", "מדוע", "לא", "אכלתם", "את", "החטאת", "במקום", "[הקודש]", "שמא", "נכנס", "דמה", "לפני", "ולפנים", "אמר", "לו", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא", "את", "דמה", "(אל", "הקדש", "פנימה)"]

abbrev mustBurn (bloodInside impure : Bool) : Bool := bloodInside || impure

theorem textualCase (i : Bool) :
    ((words.drop 18).take 5 = ["שמא", "נכנס", "דמה", "לפני", "ולפנים"]) ∧
    (mustBurn true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 28).take 5 = ["הן", "לא", "הובא", "את", "דמה"]) ∧
    (mustBurn false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BloodNotBroughtInside
