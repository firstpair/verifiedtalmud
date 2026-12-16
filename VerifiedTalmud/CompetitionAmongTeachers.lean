import VerifiedTalmud.Catalog
/-! 22a:1. The first two words qualify the rivalry as that of teachers. The attribution to Rav Yosef comes from the end of 21b. Model the direction of the reply by strict order on levels of wisdom. This formalizes the meaning of increase without estimating a real effect. -/
namespace Talmud.CompetitionAmongTeachers
open Catalog

def words : List String := ["קנאת", "סופרים", "תרבה", "חכמה"]

abbrev increase477 (before after : Nat) := before < after

theorem textualCase  :
    ((words.drop 0).take 2 = ["קנאת", "סופרים"]) ∧
    (words.take 2 = ["קנאת","סופרים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    ((words.drop 2).take 2 = ["תרבה", "חכמה"]) ∧
    (increase477 a b → ¬ increase477 b a ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  unfold increase477
  omega

end Talmud.CompetitionAmongTeachers
