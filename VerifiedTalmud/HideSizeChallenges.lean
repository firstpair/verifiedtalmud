import VerifiedTalmud.Catalog

namespace Talmud.HideSizeChallenges
open Catalog
set_option autoImplicit false

def reading (p : Person) (k t s : Prop) := p=«ulla» ∧ ((k → t ∧ s) ∧ (¬k → ¬t ∧ ¬s))

theorem same (k t s : Prop) (x : reading «ulla» k t s) : (t ↔ s) ∧ (s ↔ k) := by
  unfold reading at *
  grind

theorem conflict (k t s : Prop) (x : t≠s) : ¬reading «ulla» k t s ∧ ¬reading «ulla» (¬k) t s := by
  unfold reading at *
  grind

end Talmud.HideSizeChallenges
