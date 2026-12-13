import VerifiedTalmud.Catalog

namespace Talmud.BucketAuthorization
open Catalog
set_option autoImplicit false

def acquire (p : Person) (a b d : Prop) := p=«rabbi-elazar-b-pedat» ∧ (a ∧ (b ∨ d))

theorem bucket (a d : Prop) : (acquire «rabbi-elazar-b-pedat» a True d ∧ ¬ acquire «rabbi-elazar-b-pedat» a False d) ↔ a ∧ ¬d := by
  unfold acquire at *
  grind

theorem insufficient (b d : Prop) : ¬ acquire «rabbi-elazar-b-pedat» False b d ∧ (acquire «rabbi-elazar-b-pedat» True b d ↔ b ∨ d) := by
  unfold acquire at *
  grind

end Talmud.BucketAuthorization
