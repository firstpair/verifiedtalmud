import VerifiedTalmud.Catalog
/-! 8b:1. Count full days elapsed by the festival. During the thirty-day interval the memory concern remains even if no fee is paid. The first component tracks spending festival funds on a fee. The second tracks continuing grief. With no fee the two differ exactly inside the interval. -/
namespace Talmud.TheUnpaidEulogyAndTheFestival
open Catalog

def words : List String := ["לפי", "שאין", "המת", "משתכח", "מן", "הלב", "שלשים", "יום", "מאי", "בינייהו", "איכא", "בינייהו", "דקעביד", "בחנם:"]

abbrev reasons180 (days : Nat) (paid : Bool) := (paid, decide (days < 30))

theorem textualCase (d : Nat) :
    ((words.drop 0).take 8 = ["לפי", "שאין", "המת", "משתכח", "מן", "הלב", "שלשים", "יום"]) ∧
    ((reasons180 d false).2 = true ↔ d < 30) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (d : Nat) :
    ((words.drop 8).take 6 = ["מאי", "בינייהו", "איכא", "בינייהו", "דקעביד", "בחנם:"]) ∧
    ((reasons180 d false).1 ≠ (reasons180 d false).2 ↔ d < 30) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.TheUnpaidEulogyAndTheFestival
