import VerifiedTalmud.Catalog

namespace Talmud.OrganComparison
open Catalog
set_option autoImplicit false

def reply (p : Person) (d l r : Prop) := p=«rav-ashi» ∧ ((d → l) ∧ (l → ¬r))

theorem exclude (d l r : Prop) (x : reply «rav-ashi» d l r) (y : d) : ¬r ∧ ¬(l → r) := by
  unfold reply at *
  grind

theorem limit : reply «rav-ashi» False False True ∧ reply «rav-ashi» False False False := by
  unfold reply at *
  grind

end Talmud.OrganComparison
