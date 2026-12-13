import VerifiedTalmud.Catalog

namespace Talmud.TwoSidedThreshold
open Catalog

/- SOURCE: Menachot 57a:3–4.
MODELING: Use Yohanan's example as a contrast between meeting the partial threshold on both sides and meeting it on just one. This numerical test abstracts the text's limited degree of preparation. -/

def both (p : Person) (first : Nat) (second : Nat) (minimum : Nat) := p=«rabbi-yochanan-b-napacha» ∧ minimum≤first ∧ minimum≤second

def aggregateRule (first : Nat) (second : Nat) (minimum : Nat) := 2*minimum≤first+second

theorem onewayImplication (first : Nat) (second : Nat) (minimum : Nat) : both «rabbi-yochanan-b-napacha» first second minimum → aggregateRule first second minimum := by
  unfold both aggregateRule at *
  grind

theorem unevenDistribution (first : Nat) (second : Nat) (minimum : Nat) : aggregateRule first second minimum → second<minimum → minimum<first ∧ ¬both «rabbi-yochanan-b-napacha» first second minimum := by
  unfold both aggregateRule at *
  grind

end Talmud.TwoSidedThreshold
