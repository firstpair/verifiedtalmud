import VerifiedTalmud.Catalog
/-! 8a:3–4. Number dedication, melika and blood application one through three. Assume the rites occur in sequence. Track eligibility for the listed eating liabilities, assuming their respective further conditions. -/
namespace Talmud.TheBirdOfferingFromDedicationToSprinkling
open Catalog

def paragraph3 : List String := ["מתני׳", "חטאת", "העוף", "מועלין", "בה", "משהוקדשה", "נמלקה", "הוכשרה", "להפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה"]
def paragraph4 : List String := ["הוזה", "דמה", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ואין", "בה", "מעילה"]

def words : List String := paragraph3 ++ paragraph4
abbrev misuse (stage : Nat) := 1 ≤ stage ∧ stage < 3
abbrev susceptible (stage : Nat) := 2 ≤ stage
abbrev eatingLiabilities (stage : Nat) := 3 ≤ stage

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["חטאת", "העוף", "מועלין", "בה", "משהוקדשה"] ∧
     (words.drop 6).take 5 = ["נמלקה", "הוכשרה", "להפסל", "בטבול", "יום"]) ∧
    ((misuse n ∧ susceptible n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold misuse susceptible
  omega

theorem consequence (n : Nat) :
    ((words.drop 14).take 11 = ["הוזה", "דמה", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ואין", "בה", "מעילה"]) ∧
    (1 ≤ n → (eatingLiabilities n ↔ ¬ misuse n)) := by
  refine ⟨by decide, ?_⟩
  unfold eatingLiabilities misuse
  omega

end Talmud.TheBirdOfferingFromDedicationToSprinkling
