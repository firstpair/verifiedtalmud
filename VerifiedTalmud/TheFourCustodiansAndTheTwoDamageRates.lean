import VerifiedTalmud.Catalog
/-! 44b:22. Measure damage in two equal halves. The four custodians take the owner’s place under the same schedule. For each custodian the difference between full and half damage equals one half of the loss. -/
namespace Talmud.TheFourCustodiansAndTheTwoDamageRates
open Catalog

def words : List String := ["מסרו", "לשומר", "חנם", "ולשואל", "לנושא", "שכר", "ולשוכר", "נכנסו", "תחת", "הבעלים", "מועד", "משלם", "נזק", "שלם", "ותם", "משלם", "חצי", "נזק:"]

inductive Custodian107 where | unpaid | borrower | paid | renter
abbrev due107 (warned : Bool) (half : Nat) := if warned then half + half else half
def schedule107 : Custodian107 → Bool → Nat → Nat
  | .unpaid | .borrower | .paid | .renter => due107

theorem textualCase (c : Custodian107) (h : Nat) :
    ((words.drop 1).take 9 = ["לשומר", "חנם", "ולשואל", "לנושא", "שכר", "ולשוכר", "נכנסו", "תחת", "הבעלים"] ∧
     (words.drop 10).take 4 = ["מועד", "משלם", "נזק", "שלם"]) ∧
    (schedule107 c true h = h + h) := by
  refine ⟨by decide, ?_⟩
  cases c <;> rfl

theorem consequence (c : Custodian107) (h : Nat) :
    ((words.drop 10).take 8 = ["מועד", "משלם", "נזק", "שלם", "ותם", "משלם", "חצי", "נזק:"]) ∧
    (schedule107 c true h - schedule107 c false h = h) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [schedule107, due107]

end Talmud.TheFourCustodiansAndTheTwoDamageRates
