import VerifiedTalmud.Catalog

namespace Talmud.GenerationResponse
open Catalog
set_option autoImplicit false

def account (r i c : Prop) := ((r → i) ∧ (¬r → c))

theorem absent (r i c : Prop) (x : account r i c) (y : ¬i) : c ∧ ¬r := by
  unfold account at *
  grind

theorem overlap : account True True True ∧ account False True True ∧ ¬account True False False := by
  unfold account at *
  grind

end Talmud.GenerationResponse
