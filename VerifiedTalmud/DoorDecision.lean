import VerifiedTalmud.Catalog

namespace Talmud.DoorDecision
open Catalog
set_option autoImplicit false

/- Vessel at a different entrance after death. Times are offsets
   from death. Decision is assumed effective at the decision time. -/
def clear (p : Person) (decision exposure : Nat) :=
  p = «rabbah-b-nachmani» ∧ decision ≤ exposure

theorem separating_times (d e t : Nat) :
    clear «rabbah-b-nachmani» d t ∧ ¬clear «rabbah-b-nachmani» e t ↔ d ≤ t ∧ t < e := by
  simp [clear]

theorem retrospect (d : Nat) :
    (∀ t, clear «rabbah-b-nachmani» d t) ↔ d = 0 := by
  constructor
  · intro h
    have := (h 0).2
    omega
  · rintro rfl t
    exact ⟨rfl,Nat.zero_le _⟩

theorem identifiable (a b : Nat) :
    (∀ t, clear «rabbah-b-nachmani» a t ↔ clear «rabbah-b-nachmani» b t) ↔ a = b := by
  constructor
  · intro h
    have x := ((h a).mp ⟨rfl,Nat.le_refl _⟩).2
    have y := ((h b).mpr ⟨rfl,Nat.le_refl _⟩).2
    omega
  · rintro rfl t
    exact Iff.rfl

end Talmud.DoorDecision
