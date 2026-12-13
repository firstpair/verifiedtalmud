import VerifiedTalmud.Catalog

namespace Talmud.HolyBenefit
open Catalog
set_option autoImplicit false

def analogy (p : Person) (e b u v : Prop) := p=«shimon-bar-yochai» ∧ ((e ↔ u) ∧ (b ↔ v))

theorem transfer (e b u v : Prop) (h : analogy «shimon-bar-yochai» e b u v) (t : ¬e ∧ b) : ¬u ∧ v ∧ ¬(v → u) := by
  unfold analogy at *
  grind

theorem fault (e b u v : Prop) (a : ¬e) (t : ¬u) : (¬analogy «shimon-bar-yochai» e b u v ↔ ¬(b ↔ v)) := by
  unfold analogy at *
  grind

end Talmud.HolyBenefit
