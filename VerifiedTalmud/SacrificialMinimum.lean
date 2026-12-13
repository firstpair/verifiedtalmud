import VerifiedTalmud.Catalog

namespace Talmud.SacrificialMinimum
open Catalog

/- SOURCE: Nazir 36a:1–2.
MODELING: Contrast Abaye's sub-olive view and Zeiri’s combination proposal for leaven. Assume positive leaven and express the olive measure in arbitrary units. -/

def sacrificialMinimum (p : Person) (leaven : Nat) (added : Nat) (olive : Nat) :=
 (p=abaye ∧ (0<leaven)) ∨ (p=«zeiri» ∧ (0<leaven ∧ olive≤leaven+added))

theorem contrast (leaven : Nat) (added : Nat) (olive : Nat) : sacrificialMinimum abaye leaven added olive ∧ ¬sacrificialMinimum «zeiri» leaven added olive ↔ 0<leaven ∧ leaven+added<olive := by
  have ne : abaye ≠ «zeiri» := by decide
  unfold sacrificialMinimum; grind

theorem intersection (leaven : Nat) (added : Nat) (olive : Nat) : sacrificialMinimum «zeiri» leaven added olive ↔ 0<leaven ∧ olive-leaven≤added := by
  have ne : abaye ≠ «zeiri» := by decide
  unfold sacrificialMinimum; grind

end Talmud.SacrificialMinimum
