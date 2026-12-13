import VerifiedTalmud.Catalog

namespace Talmud.OmerDelay
open Catalog
set_option autoImplicit false

/-! DISPUTE comparison while the offering is in use. MODEL
ordinary time to bring versus actual completion after an extra delay. -/
def free (view : Option Person) (usual delay now : Nat) :=
  usual + delay ≤ now ∨ view = some «rabbi-yochanan-b-napacha» ∧ usual ≤ now

theorem window (u d n : Nat) :
    (free (some «rabbi-yochanan-b-napacha») u d n ∧ ¬free none u d n) ↔
    u ≤ n ∧ n < u+d := by
  simp [free]
  omega

theorem observable (u d : Nat) :
    (∃ n, free (some «rabbi-yochanan-b-napacha») u d n ∧ ¬free none u d n) ↔ 0 < d := by
  simp only [window]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨u,by omega⟩

theorem recover_delay (u n : Nat) (h : u ≤ n) :
    (free (some «rabbi-yochanan-b-napacha») u (n-u) n ∧
      ¬free none u (n-u+1) n) := by
  simp [free,h]
  omega

end Talmud.OmerDelay
