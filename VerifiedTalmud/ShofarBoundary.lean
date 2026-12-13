import VerifiedTalmud.Catalog

namespace Talmud.ShofarBoundary
open Catalog
set_option autoImplicit false

/- Intending two signals in a single sustained sound:
   zero and duration are its only actual boundaries. -/
def piece (via : Person) (duration start stop : Nat) :=
  via = «rebbi-abba-b-zamina» ∧ start = 0 ∧ stop = duration ∧ start < stop

theorem no_parts (d cut : Nat) (a : 0 < cut) (b : cut < d) :
    ¬piece «rebbi-abba-b-zamina» d 0 cut ∧
    ¬piece «rebbi-abba-b-zamina» d cut d := by
  simp [piece]
  omega

theorem no_double (d a b c : Nat) :
    ¬(piece «rebbi-abba-b-zamina» d a b ∧ piece «rebbi-abba-b-zamina» d b c) := by
  simp [piece]
  omega

theorem length_insufficient (minimum : Nat) (h : minimum > 0) :
    ∃ d k, minimum ≤ k ∧ minimum ≤ d-k ∧
      ¬piece «rebbi-abba-b-zamina» d 0 k ∧ ¬piece «rebbi-abba-b-zamina» d k d :=
  ⟨2*minimum,minimum,by omega,by omega,no_parts _ _ h (by omega)⟩

end Talmud.ShofarBoundary
