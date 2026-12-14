import VerifiedTalmud.Catalog

namespace Talmud.ComparativeWordsObjection
open Catalog
set_option autoImplicit false

def explicit (p : Person) (u d : Prop) := p=«rabbi-yirmeyah» ∧ (u ∧ d)

theorem missing (u d : Prop) (k : ¬u ∨ ¬d) : ¬explicit «rabbi-yirmeyah» u d ∧ ¬explicit «rabbi-yirmeyah» d u := by
  unfold explicit at *
  grind

theorem partialSupply : ¬explicit «rabbi-yirmeyah» True False ∧ ¬explicit «rabbi-yirmeyah» False True := by
  unfold explicit at *
  grind

end Talmud.ComparativeWordsObjection
