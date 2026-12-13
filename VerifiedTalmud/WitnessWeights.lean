import VerifiedTalmud.Catalog

namespace Talmud.WitnessWeights
open Catalog

/- SOURCE: Shevuot 42a:10–11.
MODELING: Compare Rav Pappa's numerical approach with Rav Huna son of Rav Yehoshua's distinction between ordinary pairs and explicit larger numbers. Count overcoming stipulated credibility. -/

def numeric (p : Person) (stipulated : Nat) (actual : Nat) := p=«rav-pappa» ∧ 2≤stipulated ∧ stipulated<actual

def qualified (p : Person) (stipulated : Nat) (actual : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 3≤stipulated ∧ stipulated<actual

theorem exactObjection (stipulated : Nat) (actual : Nat) : ¬(numeric «rav-pappa» stipulated actual ↔ qualified «rav-huna-b-r-yehoshua» stipulated actual) ↔ stipulated=2 ∧ 2<actual := by
  unfold numeric qualified at *
  grind

theorem explicitCount (stipulated : Nat) (actual : Nat) : stipulated=3 → (numeric «rav-pappa» stipulated actual ∧ qualified «rav-huna-b-r-yehoshua» stipulated actual ↔ 4≤actual) := by
  unfold numeric qualified at *
  grind

end Talmud.WitnessWeights
