import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 104a:2. Pappa treats the first two mishnayot as applicable to both tenure forms, thereafter separating them.
MODEL: For a prefix of at least two teachings assume each later unit has exactly one application. Count applications to the two forms separately.
-/
namespace Talmud.TenancyApplicability
open Catalog

def counts (v : Person) (n fixed share : Nat) :=
  v=«rav-pappa» ∧ n≥2 ∧ fixed≥2 ∧ share≥2 ∧ fixed-2+(share-2)=n-2

theorem overlap (n a b : Nat) (h : counts «rav-pappa» n a b) :
    a+b=n+2 ∧ max a b≤n := by
  unfold counts at h; omega

theorem balanced (n : Nat) :
    (∃ a, counts «rav-pappa» n a a) ↔ n≥2 ∧ n%2=0 := by
  constructor
  · rintro ⟨a,h⟩; unfold counts at h; omega
  · intro h; exact ⟨n/2+1,by simp [counts]; omega⟩

end Talmud.TenancyApplicability
