import VerifiedTalmud.Catalog

namespace Talmud.SabbathComparison
open Catalog
set_option autoImplicit false

def schedule (m b t : Nat) := (b=m+2 ∧ t=b+1)

theorem eliminate (m b t : Nat) (h : schedule m b t) : t=m+3 ∧ ¬ schedule m b (m+1) := by
  unfold schedule at *
  grind

theorem advance (m b t u v : Nat) (x : schedule m b t) (y : schedule u v 13) (h : t=15) : u+2=m ∧ v+2=b := by
  unfold schedule at *
  grind

end Talmud.SabbathComparison
