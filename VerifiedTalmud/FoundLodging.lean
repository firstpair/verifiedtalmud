import VerifiedTalmud.Catalog

namespace Talmud.FoundLodging
open Catalog
set_option autoImplicit false

def consensus (p : Person) (i a : Prop) := p=«rabbi-yirmeyah» ∧ ¬i ∧ a ∨ p=«rabbi-yose-b-chalafta» ∧ i ∧ ¬a

theorem which (i a : Prop) : (consensus «rabbi-yirmeyah» i a ∨ consensus «rabbi-yose-b-chalafta» i a) ↔ ¬(i ↔ a) := by
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold consensus at *
  grind

theorem swap (i a : Prop) : consensus «rabbi-yirmeyah» i a ↔ consensus «rabbi-yose-b-chalafta» (¬i) (¬a) := by
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold consensus at *
  grind

end Talmud.FoundLodging
