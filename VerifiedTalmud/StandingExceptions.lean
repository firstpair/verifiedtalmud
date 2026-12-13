import VerifiedTalmud.Catalog

namespace Talmud.StandingExceptions
open Catalog
set_option autoImplicit false

/- Count a group with overlapping exceptions. -/
def excused (p : Person) (mourning sick both rest : Nat) (total exempt : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ both ≤ mourning ∧ both ≤ sick ∧
    exempt + both = mourning+sick ∧ total = exempt+rest

theorem bounds (m s b r n e : Nat)
    (h : excused «rabbi-yochanan-b-napacha» m s b r n e) :
    max m s ≤ e ∧ e ≤ min n (m+s) ∧ (e=m+s ↔ b=0) := by
  unfold excused at h
  omega

theorem attainable (m s n e : Nat) :
    (∃ b r, excused «rabbi-yochanan-b-napacha» m s b r n e) ↔
    max m s ≤ e ∧ e ≤ min n (m+s) := by
  constructor
  · rintro ⟨b,r,h⟩
    exact ⟨(bounds _ _ _ _ _ _ h).1,(bounds _ _ _ _ _ _ h).2.1⟩
  · intro h
    exact ⟨m+s-e,n-e,rfl,by omega,by omega,by omega,by omega⟩

theorem overlap_unknown :
    (∃ b r, excused «rabbi-yochanan-b-napacha» 1 1 b r 2 1) ∧
    (∃ b r, excused «rabbi-yochanan-b-napacha» 1 1 b r 2 2) :=
  ⟨⟨1,1,rfl,by decide⟩,⟨0,0,rfl,by decide⟩⟩

end Talmud.StandingExceptions
