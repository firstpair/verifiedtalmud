import VerifiedTalmud.Catalog
/-! 43b:8. For the doubtful impurity cases under discussion the private domain yields impurity and the public domain yields purity. Any fixed answer conflicts with one of the two examples. The discussion locates the domain distinction in the tradition from sota. -/
namespace Talmud.CompetingAnalogiesForDoubtfulImpurity
open Catalog

def words : List String := ["ומאי", "שנא", "מספק", "טומאה", "ברשות", "היחיד", "דספקו", "טמא", "וליטעמיך", "נידמייה", "לספק", "טומאה", "ברשות", "הרבים", "דספקו", "טהור", "אלא", "התם", "הלכתא", "גמירי", "לה", "מסוטה"]

inductive Domain161 where | privateArea | publicArea deriving DecidableEq
open Domain161
abbrev impure161 (d : Domain161) := d == privateArea

theorem textualCase (d : Domain161) :
    ((words.drop 4).take 4 = ["ברשות", "היחיד", "דספקו", "טמא"] ∧
     (words.drop 12).take 4 = ["ברשות", "הרבים", "דספקו", "טהור"]) ∧
    (impure161 d = true ↔ d = privateArea) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 8).take 8 = ["וליטעמיך", "נידמייה", "לספק", "טומאה", "ברשות", "הרבים", "דספקו", "טהור"] ∧
     (words.drop 16).take 6 = ["אלא", "התם", "הלכתא", "גמירי", "לה", "מסוטה"]) ∧
    (¬ (r = impure161 privateArea ∧ r = impure161 publicArea)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CompetingAnalogiesForDoubtfulImpurity
