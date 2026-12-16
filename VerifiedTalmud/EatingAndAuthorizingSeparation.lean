import VerifiedTalmud.Catalog
/-! 86a:10. Grant the baraita’s comparison of eating teruma through a priestly marriage with eating the lighter tithe through a Levitical one. The stricter permission forces the lighter. Knowing both eating permissions leaves delegation unsettled. Both values of authorization are compatible with the comparison alone. -/
namespace Talmud.EatingAndAuthorizingSeparation
open Catalog

def words : List String := ["אתה", "אומר", "רשות", "לתרום", "או", "אינו", "אלא", "לאכול", "אמרת", "תרומה", "חמורה", "אוכלת", "מעשר", "הקל", "לא", "כל", "שכן", "אלא", "לימד", "על", "נשואה", "בת", "ישראל", "שנותנת", "רשות", "לתרום"]

abbrev inference321 (strict lenient : Bool) := strict = true → lenient = true

theorem textualCase (l : Bool) :
    ((words.drop 9).take 8 = ["תרומה", "חמורה", "אוכלת", "מעשר", "הקל", "לא", "כל", "שכן"]) ∧
    (inference321 true l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    ((words.drop 17).take 9 = ["אלא", "לימד", "על", "נשואה", "בת", "ישראל", "שנותנת", "רשות", "לתרום"]) ∧
    (∃ authorization : Bool, authorization = a ∧ inference321 true true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EatingAndAuthorizingSeparation
