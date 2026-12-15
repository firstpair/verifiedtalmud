import VerifiedTalmud.Catalog
/-! 88b:10–12. Use the measure in the reconstructed opening. Do not choose between numbered identities for Eliezer ben Yaakov. Use whole cubits of covered drain and hold all other conditions fixed. -/
namespace Talmud.FourCubitsAndTheReconstructedOpening
open Catalog

def paragraph10 : List String := ["והא", "מדסיפא", "ר'", "אליעזר", "בן", "יעקב", "רישא", "לאו", "ר\"א", "בן", "יעקב"]
def paragraph11 : List String := ["כולה", "ר\"א", "בן", "יעקב", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "חצר", "שהיא", "פחותה", "מד'", "אמות", "אין", "שופכין", "לתוכה", "מים", "בשבת", "הא", "ד'", "אמות", "שופכין", "שר\"א", "בן", "יעקב", "אומר", "ביב", "הקמור", "ד'", "אמות", "ברה\"ר", "שופכין", "לתוכו", "מים", "בשבת:"]
def paragraph12 : List String := ["ר\"א", "בן", "יעקב", "אומר", "ביב", "הקמור:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sufficient (n : Nat) := 4 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 20).take 14 = ["חצר", "שהיא", "פחותה", "מד'", "אמות", "אין", "שופכין", "לתוכה", "מים", "בשבת", "הא", "ד'", "אמות", "שופכין"]) ∧
    (¬ sufficient n ∧ sufficient (n+1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem consequence (n k : Nat) :
    ((words.drop 38).take 9 = ["ביב", "הקמור", "ד'", "אמות", "ברה\"ר", "שופכין", "לתוכו", "מים", "בשבת:"]) ∧
    (sufficient (n+k) ↔ 4-n ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

end Talmud.FourCubitsAndTheReconstructedOpening
