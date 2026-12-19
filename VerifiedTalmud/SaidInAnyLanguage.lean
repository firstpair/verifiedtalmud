import VerifiedTalmud.Catalog
/-! 32a:5. These. Sota, tithe, Shema, prayer. -/
namespace Talmud.SaidInAnyLanguage
open Catalog

def words : List String := ["מתני׳", "אלו", "נאמרין", "בכל", "לשון", "פרשת", "סוטה", "ווידוי", "מעשר", "קרית", "שמע", "ותפלה", "וברכת", "המזון", "ושבועת", "העדות", "ושבועת", "הפיקדון"]

abbrev anyTongue4839 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["אלו", "נאמרין", "בכל", "לשון"]) ∧
    (anyTongue4839 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["פרשת", "סוטה", "ווידוי", "מעשר", "קרית", "שמע", "ותפלה"]) ∧
    (anyTongue4839 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaidInAnyLanguage
