import VerifiedTalmud.Catalog

namespace Talmud.RecitalPosture
open Catalog
set_option autoImplicit false

/- In the reported episode true stands for upright. -/
def scene (a b : Person) (posture : Person → Prop) :=
  a = «rabbi-elazar-b-azaryah» ∧ b = «rabbi-yishmael-b-elisha» ∧
  posture a ∧ ¬posture b

theorem cannot_generalize (p : Person → Prop)
    (h : scene «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» p) :
    ¬∃ fixed, ∀ x, x = «rabbi-elazar-b-azaryah» ∨ x = «rabbi-yishmael-b-elisha» →
    (p x ↔ fixed) := by
  rintro ⟨f,u⟩
  exact h.2.2.2 ((u _ (.inr rfl)).mpr ((u _ (.inl rfl)).mp h.2.2.1))

theorem matching_first :
    ∃ f g : Person → Prop, scene «rabbi-elazar-b-azaryah» «rabbi-yishmael-b-elisha» f ∧
    (∀ x : Person, g x) ∧ (f «rabbi-elazar-b-azaryah» ↔ g «rabbi-elazar-b-azaryah») := by
  refine ⟨fun x => x = «rabbi-elazar-b-azaryah»,fun _ => True,?_,fun _ => trivial,by simp⟩
  exact ⟨rfl,rfl,rfl,by decide⟩

end Talmud.RecitalPosture
