import VerifiedTalmud.Catalog

namespace Talmud.AnnualArrangement
open Catalog
set_option autoImplicit false

def similar (p : Person) (w s : Nat) := p=«rabbi-kohen» ∧ (w+1=s ∨ s+1=w)

theorem intervening (w b s : Nat) (x : w<b) (y : b<s) : ¬similar «rabbi-kohen» w s := by
  unfold similar at *
  grind

theorem middle (w s b : Nat) (x : similar «rabbi-kohen» w s) (y : similar «rabbi-kohen» b s) (z : b≠w) : w<s ∧ s<b ∨ b<s ∧ s<w := by
  unfold similar at *
  grind

end Talmud.AnnualArrangement
