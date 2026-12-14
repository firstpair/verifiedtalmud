import VerifiedTalmud.Catalog

namespace Talmud.ExilePreference
open Catalog
set_option autoImplicit false

def ordering (p : Person) (b r s : Nat) := p=«rabbi-chiyya» ∧ (b<r ∧ r<s)

theorem change (b r s : Nat) (x : ordering «rabbi-chiyya» b r s) : b+2≤s ∧ ¬(s≤b) := by
  unfold ordering at *
  grind

theorem enough (b s : Nat) : (∃ r : Nat, ordering «rabbi-chiyya» b r s) ↔ b+2≤s := by
  constructor
  · rintro ⟨r,h⟩
    unfold ordering at h
    omega
  · intro h
    exact ⟨b+1,rfl,by omega,by omega⟩

end Talmud.ExilePreference
