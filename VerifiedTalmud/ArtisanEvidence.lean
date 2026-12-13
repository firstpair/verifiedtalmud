import VerifiedTalmud.Catalog

namespace Talmud.ArtisanEvidence
open Catalog
set_option autoImplicit false

def consistent (p : Person) (w o a : Prop) := p=«rav-nahman-b-yitzhak» ∧ (w → ¬o) ∧ o ∧ ¬a

theorem force (w o a : Prop) (x : consistent «rav-nahman-b-yitzhak» w o a) : ¬w ∧ ¬(o → a) := by
  unfold consistent at *
  grind

theorem reject (w o a : Prop) (x : consistent «rav-nahman-b-yitzhak» w o a) : ¬(¬w → a) ∧ ¬w := by
  unfold consistent at *
  grind

end Talmud.ArtisanEvidence
