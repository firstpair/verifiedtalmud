import VerifiedTalmud.Catalog

namespace Talmud.ContinuedUnion
open Catalog
set_option autoImplicit false

def fits (p : Person) (leaves childExcluded : Prop) :=
  (p = «rabbi-yochanan-b-napacha» → leaves) ∧ (p = «rabbi-yirmeyah» → ¬leaves) ∧ ¬childExcluded

theorem noInference :
    (∃ l : Prop, fits «rabbi-yochanan-b-napacha» l False) ∧ (∃ l : Prop, fits «rabbi-yirmeyah» l False) := by
  have h : «rabbi-yochanan-b-napacha» ≠ «rabbi-yirmeyah» := by decide
  exact ⟨⟨True,by simp [fits,h]⟩,⟨False,by simp [fits,Ne.symm h]⟩⟩

theorem extra (l c : Prop) (leave : l) (h : fits «rabbi-yochanan-b-napacha» l c) :
    ¬fits «rabbi-yirmeyah» l c ∧ ¬c := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yirmeyah» := by decide
  unfold fits at *
  grind

end Talmud.ContinuedUnion
