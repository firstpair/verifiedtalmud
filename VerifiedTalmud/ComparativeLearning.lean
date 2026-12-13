import VerifiedTalmud.Catalog

namespace Talmud.ComparativeLearning
open Catalog

/- SOURCE: Nedarim 50b:3–4.
MODELING: Read Joshua’s response as a comparative hypothetical, not a claim that outward appearance precludes learning. Model learned status by a fixed threshold solely to test the objection. -/

def reply (p : Person) (actual : Nat) (counterfactual : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ actual<counterfactual

def exampleCase (actual : Nat) (threshold : Nat) := threshold≤actual

theorem consistency (actual : Nat) (counterfactual : Nat) (threshold : Nat) : reply «rabbi-yehoshua-b-hananyah» actual counterfactual → exampleCase actual threshold → threshold<counterfactual := by
  unfold reply exampleCase at *
  grind

theorem weakExclusion (actual : Nat) (threshold : Nat) : exampleCase actual threshold → ¬(actual<threshold) ∧ reply «rabbi-yehoshua-b-hananyah» actual (actual+1) := by
  unfold reply exampleCase at *
  grind

end Talmud.ComparativeLearning
