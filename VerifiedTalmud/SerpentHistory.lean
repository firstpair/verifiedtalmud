import VerifiedTalmud.Catalog

namespace Talmud.SerpentHistory
open Catalog
set_option autoImplicit false

def history (p : Person) (m w r : Nat) := p=«hezekiah» ∧ (m<w ∧ w<r)

theorem interval (m w r : Nat) (h : history «hezekiah» m w r) : r≥m+2 ∧ w-m<r-m := by
  unfold history at *
  grind

theorem possible (m r : Nat) : (∃ w : Nat, history «hezekiah» m w r) ↔ m+2≤r := by
  unfold history
  constructor
  · rintro ⟨w,h⟩
    omega
  · intro h
    exact ⟨m+1,rfl,by omega⟩

end Talmud.SerpentHistory
