import VerifiedTalmud.Catalog

namespace Talmud.ForcedVows
open Catalog
set_option autoImplicit false

def compatible (p : Person) (danger settled allowed : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (danger → allowed) ∧ (settled → ¬allowed)

theorem consistency (d s : Prop) :
    (∃ a : Prop, compatible «rabbi-yochanan-b-napacha» d s a) ↔ ¬(d ∧ s) := by
  constructor
  · rintro ⟨a,_,x,y⟩ ⟨g,k⟩
    exact y k (x g)
  · intro h
    exact ⟨d,rfl,id,fun hs hd => h ⟨hd,hs⟩⟩

theorem silence (d s : Prop) :
    compatible «rabbi-yochanan-b-napacha» d s True ∧ compatible «rabbi-yochanan-b-napacha» d s False ↔ ¬d ∧ ¬s := by
  unfold compatible
  grind

end Talmud.ForcedVows
