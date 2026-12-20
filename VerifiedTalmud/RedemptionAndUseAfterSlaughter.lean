import VerifiedTalmud.Catalog
/-! 31a:10, 31a:11, 31a:13–14. Assume every other requirement met and eventual slaughter. Compare intended human consumption with feeding dogs. Model the alternate reading as a time restriction allowing redemption for dog food. Both readings here retain slaughter as a condition for use. Use original eligible altar offerings and property for upkeep. Compare creating a substitute with paying artisans. The later discussion further restricts the first rule. -/
namespace Talmud.RedemptionAndUseAfterSlaughter
open Catalog

def paragraph10 : List String := ["כל", "הקדשים", "שנעשו", "טרפה", "אין", "פודין", "כו'", "מנא", "ה\"מ", "דת\"ר", "(דברים", "יב,", "טו)", "תזבח", "ולא", "גיזה", "ואכלת", "ולא", "לכלביך", "בשר", "ולא", "חלב", "מכאן", "שאין", "פודים", "את", "הקדשים", "להאכילן", "לכלבים"]
def paragraph11 : List String := ["איכא", "דאמרי", "תזבח", "ואכלת", "אין", "לך", "בהן", "היתר", "אלא", "משעת", "זביחה", "ואילך", "קסבר", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]
def paragraph13 : List String := ["מתני׳", "יש", "בקדשי", "מזבח", "שאין", "בקדשי", "בדק", "הבית", "ויש", "בקדשי", "בדק", "הבית", "שאין", "בקדשי", "מזבח"]
def paragraph14 : List String := ["שקדשי", "מזבח", "עושין", "תמורה", "וקדשי", "בדק", "הבית", "אין", "עושין", "תמורה", "קדשי", "מזבח", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא"]
def context31bp1 : List String := ["ולדן", "וחלבן", "אסור", "לאחר", "פדיונן", "והשוחטן", "בחוץ", "חייב", "אין", "נותנין", "מהן", "לאומנין", "בשכרן", "מה", "שאין", "כן", "בקדשי", "בדק", "הבית"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph13 ++ paragraph14

def release (first human slaughtered : Bool) :=
  slaughtered && (!first || human)

theorem humanUse (h : Bool) :
    ((words.drop 22).take 7 = ["מכאן", "שאין", "פודים", "את", "הקדשים", "להאכילן", "לכלבים"]) ∧
    (release true h true = false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem timeOfPermission (h s : Bool) :
    ((words.drop 33).take 8 = ["אין", "לך", "בהן", "היתר", "אלא", "משעת", "זביחה", "ואילך"]) ∧
    (release true h s ≠ release false h s ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem twoProperties (altar : Bool) :
    ((context31bp1.drop 8).take 5 = ["אין", "נותנין", "מהן", "לאומנין", "בשכרן"] ∧
     (words.drop 48).take 7 = ["יש", "בקדשי", "מזבח", "שאין", "בקדשי", "בדק", "הבית"] ∧
     (words.drop 62).take 4 = ["שקדשי", "מזבח", "עושין", "תמורה"]) ∧
    ((altar, !altar) = (true,false) ∨ (altar, !altar) = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases altar <;> decide

end Talmud.RedemptionAndUseAfterSlaughter
