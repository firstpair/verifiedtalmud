import VerifiedTalmud.Catalog
/-! 38a:2. The first flag marks a fixed meal, the second a bread-like food. He said “Who brings forth bread” before and the three blessings of grace after, four in all. One before the meal and three after. -/
namespace Talmud.MealFixedOnDough
open Catalog

def words : List String := ["מר", "זוטרא", "קבע", "סעודתיה", "עלויה", "וברך", "עלויה", "המוציא", "לחם", "מן", "הארץ", "ושלש", "ברכות"]

abbrev blessingsSaid (fixedMeal breadLike : Bool) : Nat := if fixedMeal && breadLike then 4 else 1

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 2).take 3 = ["קבע", "סעודתיה", "עלויה"]) ∧
    (blessingsSaid true true = 4 ∧ blessingsSaid false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (before after : Nat) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 7).take 6 = ["המוציא", "לחם", "מן", "הארץ", "ושלש", "ברכות"]) ∧
    (before = 1 → after = 3 → before + after = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MealFixedOnDough
