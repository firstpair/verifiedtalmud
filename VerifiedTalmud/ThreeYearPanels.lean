import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 56b:3-6. Akiva objects to separate testimony for each year. The report varies who visited whom.
MODEL: Assume competent pairs and three distinct yearly propositions. Compare shared coverage by the same pair against having some pair for each year.
-/
namespace Talmud.ThreeYearPanels
open Catalog

def whole (v : Person) (a b c : Nat → Prop) :=
  v=«rabbi-akiva» ∧ ∃ p, a p ∧ b p ∧ c p

theorem necessary (a b c : Nat → Prop) (h : whole «rabbi-akiva» a b c) :
    (∃ i, a i) ∧ (∃ j, b j) ∧ ∃ k, c k := by
  obtain ⟨p,u,v,w⟩:=h.2; exact ⟨⟨p,u⟩,⟨p,v⟩,⟨p,w⟩⟩

theorem overlap :
    ∃ a b c : Nat → Prop, (∃ p, a p ∧ b p) ∧ (∃ p, b p ∧ c p) ∧ (∃ p, a p ∧ c p) ∧ ¬whole «rabbi-akiva» a b c := by
  refine ⟨fun i => i<2,fun i => 0<i,fun i => i≠1,⟨1,by decide,by decide⟩,⟨2,by decide,by decide⟩,⟨0,by decide,by decide⟩,?_⟩; rintro ⟨_,i,h,k,w⟩; dsimp at *; omega

end Talmud.ThreeYearPanels
