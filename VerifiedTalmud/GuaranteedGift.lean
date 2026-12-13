import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 108b:2. Ameimar treats an apparent gift with a written guarantee as subject to the neighbor’s right.
MODEL: Consider otherwise eligible transfers. Count nonguaranteed gifts and guaranteed gifts separately from ordinary sales.
-/
namespace Talmud.GuaranteedGift
open Catalog

def subjectTo (v : Person) (sales guaranteed : Nat) :=
  sales + if v=«amemar» then guaranteed else 0

theorem reclassification (s g x : Nat) :
    subjectTo «amemar» (s-x) (g+x)=subjectTo «amemar» s g ↔ x≤s := by
  simp [subjectTo]; omega

theorem unknown (s n k : Nat) :
    (∃ g, g≤n ∧ subjectTo «amemar» s g=k) ↔ s≤k ∧ k≤s+n := by
  constructor
  · rintro ⟨g,h,m⟩; simp [subjectTo] at m; omega
  · intro h; exact ⟨k-s,by omega,by simp [subjectTo]; omega⟩

end Talmud.GuaranteedGift
