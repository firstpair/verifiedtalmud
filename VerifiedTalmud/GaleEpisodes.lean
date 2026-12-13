import VerifiedTalmud.Catalog

namespace Talmud.GaleEpisodes
open Catalog
set_option autoImplicit false

def continuous (p : Person) (s e n : Nat) := p=«abaye» ∧ (s<n ∧ s≤e ∧ e-s<120)

theorem night (s e n : Nat) (x : continuous «abaye» s e n) (y : n≤e) : e-n<120 ∧ e-n<e-s := by
  unfold continuous at *
  grind

theorem interrupt (s e n : Nat) (h : n+120≤e) : ¬continuous «abaye» s e n ∧ (s<n → 120<e-s) := by
  unfold continuous at *
  grind

end Talmud.GaleEpisodes
