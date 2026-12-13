import VerifiedTalmud.Catalog

namespace Talmud.IlfaBasin
open Catalog
set_option autoImplicit false

def overnight (p : Person) (h w : Prop) := p=«ilfa» ∧ ((h → w) ∧ (¬h → ¬w))

theorem vessel (h w : Prop) (x : overnight «ilfa» h w) : (¬w ↔ ¬h) ∧ (w → h) := by
  unfold overnight at *
  grind

theorem difference (h w : Prop) (x : overnight «ilfa» h w) : overnight «ilfa» (¬h) (¬w) ∧ ¬overnight «ilfa» (¬h) w := by
  unfold overnight at *
  by_cases k : h <;> grind

end Talmud.IlfaBasin
