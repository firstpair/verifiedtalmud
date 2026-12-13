import VerifiedTalmud.Catalog

namespace Talmud.OathAftermath
open Catalog
set_option autoImplicit false

def aftermath (p : Person) (administered improper consequence : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ (consequence ↔ administered ∧ improper)) ∨
  (p = «rabbi-elazar-b-pedat» ∧ ¬consequence)

theorem agreement (a i : Prop) :
    (∃ c : Prop, aftermath «rabbi-yochanan-b-napacha» a i c ∧ aftermath «rabbi-elazar-b-pedat» a i c)
      ↔ ¬(a ∧ i) := by
  simp [aftermath, show «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» by decide,
    show «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» by decide]
  constructor
  · rintro ⟨c,h,g⟩
    grind
  · intro h
    exact ⟨False,by grind,id⟩

theorem authorization :
    ∃ a i c : Prop, aftermath «rabbi-yochanan-b-napacha» a i c ∧ i ∧ c := by
  exact ⟨True,True,True,.inl ⟨rfl,by simp⟩,trivial,trivial⟩

end Talmud.OathAftermath
