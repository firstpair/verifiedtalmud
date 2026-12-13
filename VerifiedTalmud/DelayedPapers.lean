import VerifiedTalmud.Catalog

namespace Talmud.DelayedPapers
open Catalog
set_option autoImplicit false

def late (speaker : Person) (betrothal marriage found : Nat) :=
  (speaker = «rav-zera» ∧ betrothal ≤ found) ∨
  (speaker = «rebbi-isaac-b-haqula» ∧ marriage ≤ found)

theorem disagreement (b m f : Nat) :
    late «rav-zera» b m f ∧ ¬late «rebbi-isaac-b-haqula» b m f ↔ b ≤ f ∧ f < m := by
  simp [late,show «rav-zera» ≠ «rebbi-isaac-b-haqula» by decide,
    show «rebbi-isaac-b-haqula» ≠ «rav-zera» by decide] <;> omega

theorem detectable (b m : Nat) :
    (∃ f, late «rav-zera» b m f ∧ ¬late «rebbi-isaac-b-haqula» b m f) ↔ b < m := by
  simp only [disagreement]
  constructor
  · rintro ⟨f,a,h⟩
    omega
  · exact fun h => ⟨b,Nat.le_refl _,h⟩

end Talmud.DelayedPapers
