import VerifiedTalmud.Catalog

namespace Talmud.RecoveryEpoch
open Catalog
set_option autoImplicit false

def episodes (p : Person) (i r d : Nat) := p=«elisha» ∧ (i<r ∧ r<d)

theorem distinct (i r d : Nat) (x : episodes «elisha» i r d) : i+2≤d ∧ i≠d := by
  unfold episodes at *
  grind

theorem noRoom (i d : Nat) : (∃ r : Nat, episodes «elisha» i r d) ↔ i+2≤d := by
  unfold episodes
  constructor
  · rintro ⟨r, h⟩
    grind
  · intro h
    exact ⟨i+1, by grind⟩

end Talmud.RecoveryEpoch
