import VerifiedTalmud.Catalog

namespace Talmud.DebtSeizure
open Catalog
set_option autoImplicit false

def doubt (p : Person) (d l : Prop) := p=«rav» ∧ ¬d ∧ ¬l

theorem rights (d l : Prop) (a : doubt «rav» d l) : ¬(¬d → l) ∧ ¬(¬l → d) := by
  unfold doubt at *
  grind

theorem burden (d l : Prop) : ¬doubt «rav» d l ↔ d ∨ l := by
  unfold doubt at *
  grind

end Talmud.DebtSeizure
