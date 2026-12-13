import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryCredit
open Catalog
set_option autoImplicit false

def credited (p : Person) (o v : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬o ∨ v)

theorem prior (o v : Prop) (h : o) : credited «rabbi-elazar-b-pedat» o v ↔ v := by
  unfold credited at *
  grind

theorem inference (v : Prop) : (credited «rabbi-elazar-b-pedat» True v ∧ credited «rabbi-elazar-b-pedat» False v) ↔ v := by
  unfold credited at *
  grind

end Talmud.VoluntaryCredit
