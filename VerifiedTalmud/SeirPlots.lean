import VerifiedTalmud.Catalog

namespace Talmud.SeirPlots
open Catalog
set_option autoImplicit false

/- Encode the three examples as distinct crop recommendations over
   equal reed-lengths. This tests information content, not crop science. -/
inductive Crop where | olive | grape | fig

def examples (ancestor : Person) (fit : Nat → Crop) :=
  ancestor = «seir» ∧ (∃ x, fit x = .olive) ∧ (∃ y, fit y = .grape) ∧ (∃ z, fit z = .fig)

theorem three_distinct (f : Nat → Crop) (h : examples «seir» f) :
    ∃ x y z, f x = .olive ∧ f y = .grape ∧ f z = .fig ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨_,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  exact ⟨x,y,z,hx,hy,hz,by grind,by grind,by grind⟩

theorem binary_insufficient (f : Nat → Crop) (h : examples «seir» f) :
    ¬∃ label : Nat → Bool, ∃ decode : Bool → Crop, ∀ i, decode (label i) = f i := by
  obtain ⟨x,y,z,hx,hy,hz,_⟩ := three_distinct f h
  rintro ⟨label,decode,e⟩
  have a := (e x).trans hx
  have b := (e y).trans hy
  have c := (e z).trans hz
  cases ex : label x <;> cases ey : label y <;> cases ez : label z <;> grind

def spanWidth (p : Person) (beds : Nat) :=
  if p = «rav-assi» then 6*beds + (beds+1) else 0

theorem adjacent (n : Nat) :
    8*(n+1) - spanWidth «rav-assi» (n+1) = n := by
  simp [spanWidth]
  omega

end Talmud.SeirPlots
