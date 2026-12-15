import VerifiedTalmud.Catalog
/-! 17a:13–14. Each pair puts the valuator first and the person valued second. Compare means while keeping ages fixed. Record inputs to the valuation without deciding tariff brackets. -/
namespace Talmud.ValuatorMeansAndSubjectYears
open Catalog

def paragraph13 : List String := ["גמ׳", "השג", "יד", "במעריך", "הוא", "כדכתי'", "(ויקרא", "כז,", "ח)", "אשר", "תשיג", "יד", "הנודר", "יעריכנו", "הכהן"]
def paragraph14 : List String := ["השנים", "בנידר", "בנערך", "הוא", "איידי", "דאמר", "השג", "יד", "בנודר", "אמר", "נמי", "השנים", "בנידר:"]

def words : List String := paragraph13 ++ paragraph14
abbrev assessmentInputs (means years : Nat × Nat) := (means.1, years.2)

theorem textualCase (m n s t : Nat) (y : Nat × Nat) :
    ((words.drop 1).take 4 = ["השג", "יד", "במעריך", "הוא"] ∧
     (words.drop 9).take 6 = ["אשר", "תשיג", "יד", "הנודר", "יעריכנו", "הכהן"]) ∧
    (assessmentInputs (m,s) y = assessmentInputs (n,t) y ↔ m = n) := by
  refine ⟨by decide, ?_⟩
  simp [assessmentInputs]

theorem consequence (m : Nat × Nat) (a b c d : Nat) :
    ((words.drop 15).take 4 = ["השנים", "בנידר", "בנערך", "הוא"] ∧
     (words.drop 24).take 4 = ["אמר", "נמי", "השנים", "בנידר:"]) ∧
    (assessmentInputs m (a,b) = assessmentInputs m (c,d) ↔ b = d) := by
  refine ⟨by decide, ?_⟩
  simp [assessmentInputs]

end Talmud.ValuatorMeansAndSubjectYears
