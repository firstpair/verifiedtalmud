import VerifiedTalmud.Catalog
/-! 29a:1. Use ordered stages for joint review and analysis. Leave the students unnamed because the parenthesized opening and aligned rendering differ. Use consecutive natural-number labels for stages without assuming any elapsed duration. -/
namespace Talmud.JointReviewBeforeAnalysis
open Catalog

def words : List String := ["כי", "הא", "(דרבה)", "בר", "חמא", "כי", "הוו", "קיימי", "מקמיה", "דרב", "חסדא", "מרהטי", "בגמרא", "בהדי", "הדדי", "והדר", "מעייני", "בסברא"]

abbrev sequenceOfStudy (review analysis : Nat) := review < analysis

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["דרב", "חסדא"]) else
  false

theorem textualCase (r a : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 3 = ["מקמיה", "דרב", "חסדא"] ∧
     (words.drop 11).take 7 = ["מרהטי", "בגמרא", "בהדי", "הדדי", "והדר", "מעייני", "בסברא"]) ∧
    (sequenceOfStudy r a → ¬ sequenceOfStudy a r) := by
  refine ⟨by decide, ?_⟩
  unfold sequenceOfStudy; omega

theorem consequence (r a : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 11).take 7 = ["מרהטי", "בגמרא", "בהדי", "הדדי", "והדר", "מעייני", "בסברא"]) ∧
    (sequenceOfStudy r (r+1) ∧ (sequenceOfStudy r a → r+1 ≤ a)) := by
  refine ⟨by decide, ?_⟩
  unfold sequenceOfStudy; omega

end Talmud.JointReviewBeforeAnalysis
