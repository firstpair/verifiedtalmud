import VerifiedTalmud.Catalog
/-! 15b:10–12. Take monetary liability from the received rule. Measure loss in two equal units of size h. For positive loss the monetary award differs from full damage. A single positive example suffices to refute the proposed universal implication. The argument concerns the reason for the omitted wording. -/
namespace Talmud.PebblesAsTheExceptionToTheOmittedFormula
open Catalog

def paragraph10 : List String := ["תיובתא", "והלכתא"]
def paragraph11 : List String := ["אין", "טעמא", "מאי", "הויא", "תיובתא", "משום", "דלא", "קתני", "כמו", "שהזיק"]
def paragraph12 : List String := ["לא", "פסיקא", "ליה", "כיון", "דאיכא", "חצי", "נזק", "צרורות", "דהלכתא", "גמירא", "לה", "דממונא", "הוא", "משום", "הכי", "לא", "קתני"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev exception108 (damage payment : Nat) (monetary : Bool) := payment ≠ damage ∧ monetary = true

theorem textualCase (h : Nat) :
    ((words.drop 7).take 5 = ["משום", "דלא", "קתני", "כמו", "שהזיק"] ∧
     (words.drop 17).take 8 = ["חצי", "נזק", "צרורות", "דהלכתא", "גמירא", "לה", "דממונא", "הוא"]) ∧
    (exception108 (h+h) h true ↔ 0 < h) := by
  refine ⟨by decide, ?_⟩
  simp only [exception108, and_true]; omega

theorem consequence  :
    ((words.drop 12).take 3 = ["לא", "פסיקא", "ליה"] ∧
     (words.drop 17).take 3 = ["חצי", "נזק", "צרורות"] ∧
     (words.drop 25).take 4 = ["משום", "הכי", "לא", "קתני"]) ∧
    (¬ (∀ d p : Nat, ∀ m : Bool, exception108 d p m → m = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h 2 1 true (by decide)
  contradiction

end Talmud.PebblesAsTheExceptionToTheOmittedFormula
