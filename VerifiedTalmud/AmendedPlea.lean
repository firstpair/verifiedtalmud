import VerifiedTalmud.Catalog

namespace Talmud.AmendedPlea
open Catalog

/- SOURCE: Bava Batra 31a:4–6.
MODELING: Ulla’s amended purchase plea within the original case. Explicit exclusion of the other ancestry and returning from outside are independent bars. -/

def revise (p : Person) (denied left : Prop) := p=«ulla» ∧ ¬denied ∧ ¬left

theorem delay (d l : Prop) : revise «ulla» d False ∧ ¬revise «ulla» d l ↔ ¬d ∧ l := by
  unfold revise at *
  grind

theorem failure (d l : Prop) : ¬revise «ulla» d l ↔ d ∨ l := by
  unfold revise at *
  grind

end Talmud.AmendedPlea
