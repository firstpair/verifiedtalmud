import VerifiedTalmud.Catalog

namespace Talmud.PriestlySequence
open Catalog
set_option autoImplicit false

def preservation (p : Person) (m y : Prop) := p=«shmuel-(amora)» ∧ (y → m)

theorem difficulty (m y : Prop) (x : preservation «shmuel-(amora)» m y) (h : ¬m) : ¬y ∧ ¬(¬m → y) := by
  unfold preservation at *
  grind

theorem amendment (m : Prop) : (preservation «shmuel-(amora)» m True ∧ preservation «shmuel-(amora)» False False) ↔ m := by
  unfold preservation at *
  grind

end Talmud.PriestlySequence
