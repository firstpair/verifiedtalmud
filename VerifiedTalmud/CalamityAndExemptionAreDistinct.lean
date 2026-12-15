import VerifiedTalmud.Catalog
/-! 55b:7–8. It infers absence of calamity from absence of punishment. That implication fails when a personal exemption is possible. The reply asserts calamity while recognizing an exemption. With exemption fixed, the punishment outcome cannot distinguish presence from absence of calamity. -/
namespace Talmud.CalamityAndExemptionAreDistinct
open Catalog

def paragraph7 : List String := ["אחד", "מכל", "עריות", "ואפילו", "בהמה", "והא", "הכא", "דקלון", "איכא", "תקלה", "ליכא", "וקתני", "מומתין", "על", "ידה"]
def paragraph8 : List String := ["כיון", "דמזידה", "היא", "תקלה", "נמי", "איכא", "ורחמנא", "הוא", "דחס", "עלה", "עלה", "דידה", "חס", "אבהמה", "לא", "חס"]

def words : List String := paragraph7 ++ paragraph8
abbrev penalized (calamity exempt : Bool) := calamity && !exempt

theorem textualCase  :
    ((words.drop 7).take 4 = ["דקלון", "איכא", "תקלה", "ליכא"]) ∧
    (penalized false false = false ∧ penalized true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 18).take 7 = ["תקלה", "נמי", "איכא", "ורחמנא", "הוא", "דחס", "עלה"]) ∧
    (penalized c true = penalized (!c) true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CalamityAndExemptionAreDistinct
