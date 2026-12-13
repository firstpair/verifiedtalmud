import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 64a:4-6. Shmuel allows a worker’s contribution. Rav Yosef answers Abaye that the leniency cannot become an additional burden.
MODEL: Count participating workers among eligible substitutes. Contrast one representative with a hypothetical requirement of all. No ruling on unrelated residents.
-/
namespace Talmud.LaborerQuorum
open Catalog

def covered (v : Person) (eligible joined : Nat) :=
  v=«rav-yosef-b-chiyya» ∧ joined≤eligible ∧ 0<joined

theorem gap (n : Nat) :
    (∃ j, covered «rav-yosef-b-chiyya» n j ∧ j≠n) ↔ 2≤n := by
  constructor
  · rintro ⟨j,h,k⟩; unfold covered at h; omega
  · intro h; exact ⟨1,⟨rfl,by omega,by omega⟩,by omega⟩

theorem growth (n j m : Nat) (h : covered «rav-yosef-b-chiyya» n j) (k : 0<m) :
    covered «rav-yosef-b-chiyya» (n+m) j ∧ j<n+m := by
  unfold covered at *; exact ⟨⟨rfl,by omega,by omega⟩,by omega⟩

end Talmud.LaborerQuorum
