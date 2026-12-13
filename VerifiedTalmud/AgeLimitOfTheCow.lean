import VerifiedTalmud.Catalog
/-! 24b:10. Rabbi Yoḥanan contrasts the case before age three with age three itself. The last whole-year count before that change is two. Among cutoffs expressed as a strict upper bound, including age two but excluding three determines the cutoff uniquely. -/
namespace Talmud.AgeLimitOfTheCow
open Catalog

def words : List String := ["ר'", "יוחנן", "אמר", "גבול", "יש", "לה", "פחותה", "מבת", "ג'", "שנים", "נעקרת", "בת", "ג'", "שנים", "אינה", "נעקרת"]

def below (completedYears : Nat) := completedYears < 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 13 = ["גבול", "יש", "לה", "פחותה", "מבת", "ג'", "שנים", "נעקרת", "בת", "ג'", "שנים", "אינה", "נעקרת"]) ∧
    ((below n ∧ ¬below (n+1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

theorem consequence (c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["פחותה", "מבת", "ג'", "שנים"] ∧
     (words.drop 11).take 5 = ["בת", "ג'", "שנים", "אינה", "נעקרת"]) ∧
    ((2 < c ∧ ¬3 < c) ↔ c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AgeLimitOfTheCow
