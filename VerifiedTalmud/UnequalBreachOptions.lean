import VerifiedTalmud.Catalog

namespace Talmud.UnequalBreachOptions
open Catalog
set_option autoImplicit false

def arrangement (j u l : Prop) := ((j ∨ l) ∧ ¬l ∧ (j ∨ u))

theorem forced (j u l : Prop) (x : arrangement j u l) : j ∧ ¬(u ∧ l) := by
  unfold arrangement at *
  grind

theorem freedom : arrangement True True False ∧ arrangement True False False ∧ ¬arrangement False True False := by
  unfold arrangement at *
  grind

end Talmud.UnequalBreachOptions
