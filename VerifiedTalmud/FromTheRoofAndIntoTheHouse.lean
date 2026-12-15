import VerifiedTalmud.Catalog
/-! 51a:5–6. Use a common elevation datum. Model the parapet distinction in the two ten-handbreadth cases. Assume all other conditions of the cited case and measure upward in handbreadths. -/
namespace Talmud.FromTheRoofAndIntoTheHouse
open Catalog

def paragraph5 : List String := ["איתיביה", "(דברים", "כב,", "ח)", "כי", "יפול", "הנופל", "ממנו", "ממנו", "ולא", "בתוכו"]
def paragraph6 : List String := ["כיצד", "היתה", "רה\"ר", "גבוה", "ממנו", "עשרה", "טפחים", "ונפל", "מתוכה", "לתוכו", "פטור", "עמוקה", "ממנו", "עשרה", "טפחים", "ונפל", "מתוכו", "לתוכה", "חייב"]

def words : List String := paragraph5 ++ paragraph6
abbrev duty (roof street : Nat) := street + 10 ≤ roof

theorem textualCase (h : Nat) :
    ((words.drop 8).take 3 = ["ממנו", "ולא", "בתוכו"] ∧
     (words.drop 14).take 8 = ["גבוה", "ממנו", "עשרה", "טפחים", "ונפל", "מתוכה", "לתוכו", "פטור"]) ∧
    (¬ duty h (h+10)) := by
  refine ⟨by decide, ?_⟩
  unfold duty
  omega

theorem consequence (r s : Nat) :
    ((words.drop 22).take 8 = ["עמוקה", "ממנו", "עשרה", "טפחים", "ונפל", "מתוכו", "לתוכה", "חייב"]) ∧
    (r+10 = s ∨ s+10 = r → (duty r s ↔ s < r)) := by
  refine ⟨by decide, ?_⟩
  unfold duty
  omega

end Talmud.FromTheRoofAndIntoTheHouse
