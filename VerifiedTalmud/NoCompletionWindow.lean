import VerifiedTalmud.Catalog

namespace Talmud.NoCompletionWindow
open Catalog
set_option autoImplicit false

def schedule (p : Person) (e f t : Nat) := p=«abaye» ∧ (e<f ∧ e≤t ∧ (e≤t → f≤t))

theorem expired (e f t : Nat) (x : schedule «abaye» e f t) : f≤t ∧ t-e≥f-e := by
  unfold schedule at *
  grind

theorem noOverlap (e f t : Nat) (x : schedule «abaye» e f t) (d : Nat) : ¬(t+d<f) := by
  unfold schedule at *
  grind

end Talmud.NoCompletionWindow
