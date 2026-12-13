import VerifiedTalmud.Catalog

namespace Talmud.MannaAudiences
open Catalog
set_option autoImplicit false

def taste (p : Person) (y o c h : Prop) := p=«rabbi-yose-b-chanina» ∧ ((y → ¬h) ∧ (o → ¬h) ∧ (c → h))

theorem recover (y o c h : Prop) (k : taste «rabbi-yose-b-chanina» y o c h) (a : y ∨ o ∨ c) : (h ↔ c) ∧ (h → ¬y ∧ ¬o) := by
  unfold taste at *
  grind

theorem insufficient : taste «rabbi-yose-b-chanina» True False False False ∧ taste «rabbi-yose-b-chanina» False True False False ∧ ¬taste «rabbi-yose-b-chanina» True False True False := by
  unfold taste at *
  grind

end Talmud.MannaAudiences
