import VerifiedTalmud.Catalog

namespace Talmud.BonePhrase
open Catalog
set_option autoImplicit false

def analogy (p : Person) (f o : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (f ∨ ¬o)

theorem need (f o : Prop) : analogy «rabbi-yishmael-b-elisha» f o ∧ o ↔ f ∧ o := by
  unfold analogy at *
  grind

theorem compare (o : Prop) : analogy «rabbi-yishmael-b-elisha» True o ∧ ¬analogy «rabbi-yishmael-b-elisha» False o ↔ o := by
  unfold analogy at *
  grind

end Talmud.BonePhrase
