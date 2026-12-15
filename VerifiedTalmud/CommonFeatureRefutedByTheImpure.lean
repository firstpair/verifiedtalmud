import VerifiedTalmud.Catalog
/-! 16b:6–7. Their common feature is that their prohibition was never relaxed, unlike mourning. The flags mark the shared feature and a counterexample. An impure priest proves the point: his prohibition was relaxed for communal offerings, yet he is prohibited. -/
namespace Talmud.CommonFeatureRefutedByTheImpure
open Catalog

def paragraph6 : List String := ["איכא", "למפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרה", "מכללו"]
def paragraph7 : List String := ["טמא", "יוכיח"]

def words : List String := paragraph6 ++ paragraph7
abbrev refutes (featureShared counterexample : Bool) : Bool := featureShared && !counterexample

theorem textualCase (c : Bool) :
    ((words.drop 6).take 4 = ["שכן", "לא", "הותרה", "מכללו"]) ∧
    (refutes true false = true ∧ refutes false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 10).take 2 = ["טמא", "יוכיח"]) ∧
    (refutes true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommonFeatureRefutedByTheImpure
