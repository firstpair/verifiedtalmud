import VerifiedTalmud.Catalog

namespace Talmud.OneResident
open Catalog
set_option autoImplicit false

/- A sufficient case from the alleyway report, no converse. -/
def covered (p : Person) (residents others : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ residents = others + 1

theorem no_quota (k : Nat) :
    ∃ n m, covered «rabbi-yochanan-b-napacha» n m ∧ k * (n-m) < n := by
  refine ⟨k+1,k,⟨rfl,rfl⟩,?_⟩
  simp

theorem minority (n m : Nat) (h : covered «rabbi-yochanan-b-napacha» n m) :
    2*(n-m) < n ↔ 2 ≤ m := by
  have := h.2
  omega

theorem more_neighbors (n m k : Nat) (h : covered «rabbi-yochanan-b-napacha» n m) :
    covered «rabbi-yochanan-b-napacha» (n+k) (m+k) ∧ n+k-(m+k)=1 := by
  have := h.2
  exact ⟨⟨rfl,by omega⟩,by omega⟩

end Talmud.OneResident
