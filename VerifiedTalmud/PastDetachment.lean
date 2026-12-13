import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:6:5. Hanina son of Hillel explains the distinction between a house and a cave by a prior state of detachment.
MODEL: a history records whether material was detached at each time. Other qualifications held fixed.
-/
namespace Talmud.PastDetachment
open Catalog

def criterion (v : Person) (detached : Nat → Prop) (t : Nat) :=
  v = «hanina-son-of-rabbi-hillel» ∧ ∃ i, i≤t ∧ detached i

theorem persists (d : Nat → Prop) (i n : Nat) (h : i≤n)
    (k : criterion «hanina-son-of-rabbi-hillel» d i) :
    criterion «hanina-son-of-rabbi-hillel» d n := by
  obtain ⟨r, j, a, b⟩ := k
  exact ⟨r,j,Nat.le_trans a h,b⟩

theorem samePresent (n : Nat) :
    (∃ d e, (d n ↔ e n) ∧ criterion «hanina-son-of-rabbi-hillel» d n ∧
      ¬criterion «hanina-son-of-rabbi-hillel» e n) ↔ 0<n := by
  constructor
  · rintro ⟨d,e,a,⟨_,j,h,b⟩,k⟩
    have ne : j≠n := fun q => k ⟨rfl,n,Nat.le_refl _,a.mp (q ▸ b)⟩
    omega
  · intro h
    exact ⟨fun i => i=0,fun _ => False,by simp [criterion]; omega⟩

end Talmud.PastDetachment
