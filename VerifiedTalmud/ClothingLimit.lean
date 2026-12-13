import VerifiedTalmud.Catalog

namespace Talmud.ClothingLimit
open Catalog
set_option autoImplicit false

def limits (p : Person) (i s l : Prop) := p=«rav» ∧ (l → s) ∧ (l ↔ i)

theorem cohere (i s : Prop) : (∃ l, limits «rav» i s l) ↔ (i → s) := by
  constructor
  · rintro ⟨l,_,a,b⟩ h
    exact a (b.mpr h)
  · intro h
    exact ⟨i,rfl,h,Iff.rfl⟩

theorem limit (i s l : Prop) (x : limits «rav» i s l) (h : ¬s) : ¬i ∧ ¬l ∧ ¬limits «rav» True s l := by
  unfold limits at *
  grind

end Talmud.ClothingLimit
