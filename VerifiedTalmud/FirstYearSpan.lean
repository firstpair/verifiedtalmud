import VerifiedTalmud.Catalog

namespace Talmud.FirstYearSpan
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:8:1–2.
MODELING: Apply the common twelve-month period to the house and vineyard examples from their respective starting dates. Compare simultaneous eligibility after both have begun. -/

def firstYearSpan (house : Nat) (vine : Nat) (now : Nat) := house≤now ∧ vine≤now ∧ now<house+12 ∧ now<vine+12

theorem criterion (house : Nat) (vine : Nat) (now : Nat) : firstYearSpan house vine now ↔ max house vine≤now ∧ now<min house vine+12 := by
  unfold firstYearSpan at *
  grind

theorem consequence (house : Nat) (vine : Nat) (h : house≤vine) : firstYearSpan house vine vine ↔ vine-house<12 := by
  unfold firstYearSpan at *
  grind

end Talmud.FirstYearSpan
