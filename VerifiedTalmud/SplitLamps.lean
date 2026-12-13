import VerifiedTalmud.Catalog

namespace Talmud.SplitLamps
open Catalog
set_option autoImplicit false

def order (p : Person) (f m s : Nat) := p=«abaye» ∧ f<m ∧ m<s

theorem transitive (f m s : Nat) (h : order «abaye» f m s) : f+2≤s ∧ ¬order «abaye» s m f := by
  unfold order at *
  grind

theorem unique (f m s t : Nat) (h : order «abaye» f m s) (k : order «abaye» f t s) (a : s=f+2) : m=t ∧ t=f+1 := by
  unfold order at *
  grind

end Talmud.SplitLamps
