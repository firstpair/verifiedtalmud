import VerifiedTalmud.Catalog

namespace Talmud.ResidentDisambiguation
open Catalog
set_option autoImplicit false

def reading (r h t : Prop) := ((r → h ∧ t) ∧ (¬r → t))

theorem short (r h t : Prop) (x : reading r h t) : t ∧ (¬h → ¬r) := by
  unfold reading at *
  grind

theorem necessity : reading False False True ∧ ¬reading True False True ∧ reading True True True := by
  unfold reading at *
  grind

end Talmud.ResidentDisambiguation
