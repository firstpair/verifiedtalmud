import VerifiedTalmud.Catalog
/-! 23b:1. Both forms retain impurity while fit for a dog. Either classification conflicts with a finding that impurity has ceased for this dog-edible mass. The difficulty stands. -/
namespace Talmud.DogFitnessObjection
open Catalog

def words : List String := ["אחת", "זו", "ואחת", "זו", "עד", "לכלב", "הא", "חזיא", "לכלב", "קשיא"]

abbrev persists533 (_strictClass dogFit : Bool) := dogFit

theorem textualCase (d : Bool) :
    ((words.drop 0).take 6 = ["אחת", "זו", "ואחת", "זו", "עד", "לכלב"]) ∧
    (persists533 true d = persists533 false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 6).take 4 = ["הא", "חזיא", "לכלב", "קשיא"]) ∧
    (persists533 c true ≠ false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DogFitnessObjection
