import VerifiedTalmud.Catalog
/-! 93a:16. Blood straight from the neck fails the fitness test. The model considers only the two exclusions in these baraitot. Blood from the horn or base has already been applied. Even prior fitness cannot remove that exclusion. -/
namespace Talmud.BeforeAndAfterEligibilityForSprinkling
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "יכול", "ניתז", "מן", "הצואר", "על", "הבגד", "יהא", "טעון", "כיבוס", "ת\"ל", "אשר", "יזה", "לא", "אמרתי", "לך", "אלא", "בראוי", "להזאה", "תניא", "אידך", "יכול", "ניתז", "מן", "הקרן", "ומן", "היסוד", "יהא", "טעון", "כיבוס", "ת\"ל", "אשר", "יזה", "פרט", "לזה", "שכבר", "הוזה:"]

abbrev inScope69 (fit already : Bool) := fit && !already

theorem textualCase (f : Bool) :
    ((words.drop 3).take 5 = ["ניתז", "מן", "הצואר", "על", "הבגד"] ∧
     (words.drop 14).take 6 = ["לא", "אמרתי", "לך", "אלא", "בראוי", "להזאה"]) ∧
    (inScope69 f false = f ∧ inScope69 false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f a : Bool) :
    ((words.drop 23).take 5 = ["ניתז", "מן", "הקרן", "ומן", "היסוד"] ∧
     (words.drop 32).take 6 = ["אשר", "יזה", "פרט", "לזה", "שכבר", "הוזה:"]) ∧
    ((inScope69 f a = true ↔ f = true ∧ a = false) ∧ inScope69 f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.BeforeAndAfterEligibilityForSprinkling
