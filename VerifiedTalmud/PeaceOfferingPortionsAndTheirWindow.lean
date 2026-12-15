import VerifiedTalmud.Catalog
/-! 55a:17. Number the first day, intervening night and second day from zero. Assume the eater meets all other conditions. Household includes all the listed recipients. Restrict the comparison to the city. -/
namespace Talmud.PeaceOfferingPortionsAndTheirWindow
open Catalog

def words : List String := ["מתני׳", "שלמים", "קדשים", "קלים", "שחיטתן", "בכל", "מקום", "בעזרה", "ודמן", "טעון", "שתי", "מתנות", "שהן", "ארבע", "ונאכלין", "בכל", "העיר", "לכל", "אדם", "בכל", "מאכל", "לשני", "ימים", "ולילה", "אחד", "המורם", "מהם", "כיוצא", "בהם", "אלא", "שהמורם", "נאכל", "לכהנים", "לנשיהם", "ולבניהם", "ולעבדיהם."]

abbrev mayEat (raised household : Bool) (period : Nat) := period < 3 ∧ (raised = false ∨ household = true)

theorem textualCase (r : Bool) (n : Nat) :
    ((words.drop 21).take 8 = ["לשני", "ימים", "ולילה", "אחד", "המורם", "מהם", "כיוצא", "בהם"]) ∧
    (mayEat r true n ↔ n ≤ 2) := by
  refine ⟨by decide, ?_⟩
  simp [mayEat]; omega

theorem consequence (n : Nat) :
    ((words.drop 17).take 2 = ["לכל", "אדם"] ∧
     (words.drop 29).take 7 = ["אלא", "שהמורם", "נאכל", "לכהנים", "לנשיהם", "ולבניהם", "ולעבדיהם."]) ∧
    (mayEat false false n ∧ ¬ mayEat true false n ↔ n < 3) := by
  refine ⟨by decide, ?_⟩
  simp [mayEat]

end Talmud.PeaceOfferingPortionsAndTheirWindow
