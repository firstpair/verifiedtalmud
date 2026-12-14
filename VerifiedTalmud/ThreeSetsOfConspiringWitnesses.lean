import VerifiedTalmud.Catalog
/-! 24a:12–14. The first number is the sets of witnesses, the second the sets proven conspirators. Three sets give three testimonies, and the ox is forewarned. With the same numbers: two testimonies remain, the ox is not forewarned and its owner is exempt from full payment. The passage continues that only when the third set is refuted are all liable, since their testimony would have completed the forewarning. -/
namespace Talmud.ThreeSetsOfConspiringWitnesses
open Catalog

def paragraph12 : List String := ["העידוהו", "שנים", "בראשונה", "ושנים", "בשניה", "ושנים", "בשלישית", "הרי", "כאן", "שלש", "עדיות", "והן", "עדות", "אחת", "להזמה"]
def paragraph13 : List String := ["נמצאת", "כת", "ראשונה", "זוממת", "הרי", "כאן", "שתי", "עדיות", "והוא", "פטור", "והן", "פטורים", "נמצאת", "כת", "שניה", "זוממת", "הרי", "כאן", "עדות", "אחת", "והוא", "פטור", "והן", "פטורים"]
def paragraph14 : List String := ["נמצאת", "כת", "שלישית", "זוממת", "כולן", "חייבין", "ועל", "זה", "נאמר", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "וגו'"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev standing (sets refuted : Nat) : Nat := sets - refuted
abbrev forewarned (sets refuted : Nat) : Bool := decide (standing sets refuted ≥ 3)

theorem textualCase  :
    ((words.drop 0).take 11 = ["העידוהו", "שנים", "בראשונה", "ושנים", "בשניה", "ושנים", "בשלישית", "הרי", "כאן", "שלש", "עדיות"]) ∧
    (standing 3 0 = 3 ∧ forewarned 3 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 10 = ["נמצאת", "כת", "ראשונה", "זוממת", "הרי", "כאן", "שתי", "עדיות", "והוא", "פטור"]) ∧
    (standing 3 1 = 2 ∧ forewarned 3 1 = false ∧ forewarned 3 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSetsOfConspiringWitnesses
