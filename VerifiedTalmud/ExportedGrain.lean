import VerifiedTalmud.Catalog

namespace Talmud.ExportedGrain
open Catalog
set_option autoImplicit false

/- Grain of local or foreign origin, examined outside the Land.
   Count only the two origin classes in the export comparison. -/
def coverage (authority : Person) (localGrain foreignGrain broad narrow : Nat) :=
  authority = «rabbi-eliezer-b-hyrcanus» ∧
    broad = localGrain + foreignGrain ∧ narrow = localGrain

theorem difference (l f x y : Nat) (h : coverage «rabbi-eliezer-b-hyrcanus» l f x y) :
    x-y = f ∧ (x = y ↔ f = 0) := by
  obtain ⟨_,rfl,rfl⟩ := h
  omega

theorem inverse (x y : Nat) :
    (∃ l f, coverage «rabbi-eliezer-b-hyrcanus» l f x y) ↔ y ≤ x := by
  constructor
  · rintro ⟨l,f,_,rfl,rfl⟩
    omega
  · exact fun h => ⟨y,x-y,rfl,by omega⟩

theorem anonymous_origin (n : Nat) (h : n > 0) :
    ∃ a b, coverage «rabbi-eliezer-b-hyrcanus» n 0 n a ∧
      coverage «rabbi-eliezer-b-hyrcanus» 0 n n b ∧ a ≠ b :=
  ⟨n,0,⟨rfl,by omega⟩,⟨rfl,by omega⟩,by omega⟩

end Talmud.ExportedGrain
