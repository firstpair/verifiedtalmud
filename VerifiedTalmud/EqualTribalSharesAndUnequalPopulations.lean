import VerifiedTalmud.Catalog
/-! 122a:1. Use equal individual portions within each tribe and exact division into integral units. Multiplication by a positive rate preserves strict order. Assign each member of either tribe the other population size in land units. This gives an exact witness for any two positive unequal sizes. -/
namespace Talmud.EqualTribalSharesAndUnequalPopulations
open Catalog

def words : List String := ["תא", "שמע", "(במדבר", "כו,", "נו)", "בין", "רב", "למעט"]

abbrev land (population perPerson : Nat) := population * perPerson

theorem textualCase (a b r : Nat) :
    ((words.drop 5).take 3 = ["בין", "רב", "למעט"]) ∧
    (a < b → 0 < r → land a r < land b r) := by
  refine ⟨by decide, ?_⟩
  intro h hr; exact Nat.mul_lt_mul_of_pos_right h hr

theorem consequence (a b : Nat) :
    ((words.drop 0).take 2 = ["תא", "שמע"] ∧
     (words.drop 5).take 3 = ["בין", "רב", "למעט"]) ∧
    (0 < a → a < b → land a b = land b a ∧ b > a) := by
  refine ⟨by decide, ?_⟩
  intro _ h; exact ⟨Nat.mul_comm a b, h⟩

end Talmud.EqualTribalSharesAndUnequalPopulations
