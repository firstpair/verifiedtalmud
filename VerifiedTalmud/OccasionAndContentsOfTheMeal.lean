import VerifiedTalmud.Catalog
/-! 70b:14–16. Restrict the test to the two exclusions and the composition conditions in the discussion of the rebellious son. Consider an otherwise ordinary occasion. False indicates a substitute in place of the required item. -/
namespace Talmud.OccasionAndContentsOfTheMeal
open Catalog

def paragraph14 : List String := ["אכל", "דבר", "שהוא", "מצוה", "ודבר", "עבירה:", "דבר", "מצוה", "תנחומי", "אבלים", "דבר", "עבירה", "תענית", "ציבור"]
def paragraph15 : List String := ["וטעמא", "מאי", "אמר", "קרא", "(דברים", "כא,", "כ)", "איננו", "שומע", "בקולנו", "בקולנו", "ולא", "בקולו", "של", "מקום:"]
def paragraph16 : List String := ["אכל", "כל", "מאכל", "ולא", "אכל", "בשר", "שתה", "כל", "משקה", "ולא", "שתה", "יין", "וכו':", "אכל", "כל", "מאכל", "ולא", "אכל", "בשר", "לאיתויי", "דבילה", "קעילית", "שתה", "כל", "משקה", "ולא", "שתה", "יין", "לאיתויי", "דבש", "וחלב"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev passes (mitzva forbidden meat wine : Bool) := !(mitzva || forbidden) && meat && wine

theorem textualCase (m f : Bool) :
    ((words.drop 6).take 8 = ["דבר", "מצוה", "תנחומי", "אבלים", "דבר", "עבירה", "תענית", "ציבור"] ∧
     (words.drop 24).take 5 = ["בקולנו", "ולא", "בקולו", "של", "מקום:"]) ∧
    (passes m f true true = false ↔ m = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (meat wine : Bool) :
    ((words.drop 48).take 3 = ["לאיתויי", "דבילה", "קעילית"] ∧
     (words.drop 57).take 3 = ["לאיתויי", "דבש", "וחלב"]) ∧
    (passes false false meat wine = true ↔ meat = true ∧ wine = true) := by
  refine ⟨by decide, ?_⟩
  cases meat <;> cases wine <;> decide

end Talmud.OccasionAndContentsOfTheMeal
