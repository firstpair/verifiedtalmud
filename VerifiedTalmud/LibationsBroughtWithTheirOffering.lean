import VerifiedTalmud.Catalog
/-! 15b:12–13. The first flag records that the blood of the offering permits them. The view is cited by abbreviation in the name of Rabbi Meir. The second flag marks libations brought together with the offering and not days later. -/
namespace Talmud.LibationsBroughtWithTheirOffering
open Catalog

def paragraph12 : List String := ["גמ׳", "ת\"ר", "נסכי", "בהמה", "חייבין", "עליהן", "משום", "פיגול", "מפני", "שדם", "הזבח", "מתירן", "לקרב", "דברי", "ר\"מ"]
def paragraph13 : List String := ["אמרו", "לו", "לר\"מ", "והלא", "אדם", "מביא", "זבחו", "היום", "ונסכיו", "עד", "י'", "ימים", "אמר", "להן", "אף", "אני", "לא", "אמרתי", "אלא", "בבאין", "עם", "הזבח", "א\"ל", "אפשר", "לשנותו", "לזבח", "אחר"]

def words : List String := paragraph12 ++ paragraph13
abbrev piggul (bloodPermits broughtWithOffering : Bool) := bloodPermits && broughtWithOffering

theorem textualCase (b : Bool) :
    ((words.drop 2).take 11 = ["נסכי", "בהמה", "חייבין", "עליהן", "משום", "פיגול", "מפני", "שדם", "הזבח", "מתירן", "לקרב"]) ∧
    (piggul b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    ((words.drop 29).take 8 = ["אף", "אני", "לא", "אמרתי", "אלא", "בבאין", "עם", "הזבח"]) ∧
    (piggul true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LibationsBroughtWithTheirOffering
