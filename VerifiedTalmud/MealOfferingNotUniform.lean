import VerifiedTalmud.Catalog
/-! 107a:3. The libation accompaniment alone is entirely burned. The proposed criterion for the vow applies to the offering class as a whole. Any class containing a meal offering with a remainder eaten by priests fails uniformity, however many other members it has. -/
namespace Talmud.MealOfferingNotUniform
open Catalog

def words : List String := ["והאיכא", "מנחת", "נסכים", "כיון", "דאיכא", "מנחה", "דאכלי", "כהנים", "מינה", "לא", "פסיקא", "ליה:"]

inductive Meal where
  | withLibations | priestlyRemainder
  deriving DecidableEq
def entirelyBurned (m : Meal) := decide (m = .withLibations)
def classQualifies (members : List Meal) := members.all entirelyBurned

theorem textualCase  :
    ((words.drop 0).take 3 = ["והאיכא", "מנחת", "נסכים"]) ∧
    (classQualifies [.withLibations] = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (xs ys : List Meal) :
    ((words.drop 3).take 9 = ["כיון", "דאיכא", "מנחה", "דאכלי", "כהנים", "מינה", "לא", "פסיקא", "ליה:"]) ∧
    (classQualifies (xs ++ .priestlyRemainder :: ys) = false) := by
  refine ⟨by decide, ?_⟩
  simp [classQualifies, entirelyBurned]

end Talmud.MealOfferingNotUniform
