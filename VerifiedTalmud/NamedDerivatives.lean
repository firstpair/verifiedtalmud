import VerifiedTalmud.Catalog

namespace Talmud.NamedDerivatives
open Catalog
set_option autoImplicit false

/-! Restrict to commonly consumed derivatives. Distinguish
the two directions of a vow. None names no individual sage. -/
inductive Target where | original | derivative
inductive Reading where | first | custom
def source : Reading → Option Person
  | .first => none
  | .custom => some «rabbi-shimon-b-elazar»

def excluded (r : Reading) (rawCommon : Prop) (food : Target) :=
  match r,food with
  | .first,.original => True
  | .first,.derivative => False
  | .custom,.original => rawCommon
  | .custom,.derivative => True

theorem raw_difference (c : Prop) :
    (excluded .first c .original ↔ excluded .custom c .original) ↔ c := by
  simp [excluded]

theorem classify (r : Reading) (c : Prop) :
    excluded r c .derivative ↔ source r = some «rabbi-shimon-b-elazar» := by
  cases r <;> simp [excluded,source]

theorem reversal (c : Prop) :
    (∀ t, excluded .first c t ↔ ¬excluded .custom c t) ↔ ¬c := by
  constructor
  · exact fun k => (k .original).mp trivial
  · intro h t
    cases t <;> simp [excluded,h]

theorem both (r : Reading) (c : Prop) :
    (∀ t, excluded r c t) ↔
      source r = some «rabbi-shimon-b-elazar» ∧ c := by
  constructor
  · intro k
    have a := (classify r c).mp (k .derivative)
    refine ⟨a,?_⟩
    cases r
    · contradiction
    · exact k .original
  · rintro ⟨a,h⟩ t
    cases r
    · contradiction
    · cases t <;> simp [excluded,h]

theorem fixed_vocabulary :
    ¬ ∃ f : Target → Prop, ∀ c t, f t ↔ excluded .custom c t := by
  rintro ⟨f,h⟩
  exact (h False .original).mp ((h True .original).mpr trivial)

end Talmud.NamedDerivatives
