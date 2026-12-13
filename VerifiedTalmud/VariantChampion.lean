import VerifiedTalmud.Catalog

namespace Talmud.VariantChampion
open Catalog
set_option autoImplicit false

def names (p : Person) (q : Person) (r s : Prop) := p=«rav» ∧ q=«shmuel-(amora)» ∧ (r ↔ ¬s)

theorem alternatives (r s : Prop) (h : names «rav» «shmuel-(amora)» r s) : names «rav» «shmuel-(amora)» s r ∧ ¬ names «rav» «shmuel-(amora)» r r := by

  unfold names at *
  grind

theorem attribution (r : Prop) : (names «rav» «shmuel-(amora)» r True ↔ ¬r) ∧ (names «rav» «shmuel-(amora)» r False ↔ r) := by

  unfold names at *
  grind

end Talmud.VariantChampion
