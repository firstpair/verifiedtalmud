import VerifiedTalmud.Catalog

namespace Talmud.TitheDeclarationGap
open Catalog
set_option autoImplicit false

def proper (p : Person) (l d c : Prop) := p=«rabbi-yose-b-chanina» ∧ ((d → l) ∧ (c → d))

theorem failure (l d c : Prop) (x : proper «rabbi-yose-b-chanina» l d c) (y : ¬l) : ¬d ∧ ¬c := by
  unfold proper at *
  grind

theorem limits : proper «rabbi-yose-b-chanina» True False False ∧ proper «rabbi-yose-b-chanina» True True False := by
  unfold proper at *
  grind

end Talmud.TitheDeclarationGap
