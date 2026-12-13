import VerifiedTalmud.Catalog

namespace Talmud.JerichoNames
open Catalog
set_option autoImplicit false

/-! SOURCE both cross-cases of the name and place are barred.
MODEL only the Jericho restriction, not general building permission.
Do not infer which site Chiel used from the reported name alone. -/
def covered (site name : Prop) := site ∨ name
def cited (builder : Person) (name : Prop) := builder = «chiel» ∧ name

theorem both_cross_cases (s n : Prop) :
    (covered s n ∧ ¬(s ∧ n)) ↔ (s ↔ ¬n) := by
  unfold covered
  grind

theorem incomplete_location (s : Prop) :
    ∃ n, cited «chiel» n ∧ covered s n ∧ covered (¬s) n :=
  ⟨True,⟨rfl,trivial⟩,Or.inr trivial,Or.inr trivial⟩

theorem rename (site old newName : Prop) (h : cited «chiel» old) :
    (covered site old ∧ ¬covered site newName) ↔ ¬site ∧ ¬newName := by
  have := h.2
  unfold covered
  grind

theorem no_location_test :
    ¬∃ f : Prop → Prop, ∀ s n, f s ↔ covered s n := by
  rintro ⟨f,h⟩
  exact (h False False).mp ((h False True).mpr (Or.inr trivial)) |>.elim id id

end Talmud.JerichoNames
