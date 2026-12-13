import VerifiedTalmud.Catalog

namespace Talmud.SabbathRental
open Catalog
set_option autoImplicit false

/- Discrete opportunity window. The Sabbath boundary is start. -/
def canRent (p : Person) (arrival close start : Nat) :=
  ∃ t, arrival ≤ t ∧ t < close ∧ (p = «rabbi-hanina-b-yosef» ∨ t < start)

theorem disagreement (a c s : Nat) :
    canRent «rabbi-hanina-b-yosef» a c s ∧ ¬(∃ t, a≤t ∧ t<c ∧ t<s) ↔
    s≤a ∧ a<c := by
  constructor
  · rintro ⟨⟨t,u,v,_⟩,h⟩
    have x : ¬a<s := fun l => h ⟨a,by omega⟩
    omega
  · rintro ⟨u,v⟩
    refine ⟨⟨a,Nat.le_refl _,v,.inl rfl⟩,?_⟩
    rintro ⟨t,x,y,z⟩
    omega

theorem cutoff (s : Nat) :
    canRent «rabbi-hanina-b-yosef» s (s+1) s ∧ ¬ canRent «rabbi-hanina-b-yosef» s s s := by
  constructor
  · exact ⟨s,Nat.le_refl _,by omega,.inl rfl⟩
  · rintro ⟨t,u,v,_⟩
    omega

end Talmud.SabbathRental
