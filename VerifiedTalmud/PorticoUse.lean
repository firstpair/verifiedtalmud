import VerifiedTalmud.Catalog

namespace Talmud.PorticoUse
open Catalog
set_option autoImplicit false

def portico (p : Person) (d b a : Prop) := p=«rava» ∧ (b ∧ (a ↔ d))

theorem noPosts (d b a : Prop) (x : portico «rava» d b a) : (b ∧ ¬a ↔ ¬d) ∧ (a → b) := by
  unfold portico at *
  grind

theorem repair (d b a : Prop) (x : portico «rava» d b a) : portico «rava» True b b ∧ (portico «rava» True b a ↔ d) := by
  unfold portico at *
  grind

end Talmud.PorticoUse
