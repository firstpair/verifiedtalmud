import VerifiedTalmud.Catalog

namespace Talmud.HistoricalAbram
open Catalog
set_option autoImplicit false

def violation (p : Person) (r t : Nat) (a : Prop) := p=«bar-kappara» ∧ (a ∧ r≤t)

theorem reference (r t u : Nat) (x : t<r) (y : r≤u) : ¬violation «bar-kappara» r t True ∧ violation «bar-kappara» r u True := by
  unfold violation at *
  grind

theorem separate (r t u : Nat) (a : Prop) (x : violation «bar-kappara» r u a) (y : ¬ violation «bar-kappara» r t a) : t<r ∧ t<u := by
  unfold violation at *
  grind

end Talmud.HistoricalAbram
