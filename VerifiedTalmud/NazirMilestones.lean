import VerifiedTalmud.Catalog

namespace Talmud.NazirMilestones
open Catalog
set_option autoImplicit false

/- Completed days for the combined uncertainty case. -/
def stages (via : Person) (days : Nat) (sacred wine : Prop) :=
  via = «rabbi-chiyya» ∧ (sacred ↔ 60 ≤ days) ∧ (wine ↔ 120 ≤ days)

theorem interval (n : Nat) (s w : Prop) (h : stages «rabbi-chiyya» n s w) :
    (w → s) ∧ (s ∧ ¬w ↔ 60 ≤ n ∧ n < 120) := by
  rw [h.2.1,h.2.2]
  omega

theorem simultaneous (a b : Nat) (s w u v : Prop)
    (x : stages «rabbi-chiyya» a s w) (y : stages «rabbi-chiyya» (a+b) u v) :
    (¬s ∧ v → 60 < b) ∧ (w → v) := by
  rw [x.2.1,x.2.2,y.2.2]
  omega

theorem remaining (a : Nat) (s w : Prop) (h : stages «rabbi-chiyya» a s w)
    (mid : s ∧ ¬w) : 0 < 120-a ∧ 120-a ≤ 60 := by
  have := (interval _ _ _ h).2.mp mid
  omega

end Talmud.NazirMilestones
