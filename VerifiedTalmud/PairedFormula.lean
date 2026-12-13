import VerifiedTalmud.Catalog

namespace Talmud.PairedFormula
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:8:1–2.
MODELING: Use Jeremiah’s comparison of four formulations governing inheritance. Do not import the separately identified house. -/

def inherits (p : Person) (life death : Prop) := p=«rabbi-yirmeyah» ∧ ¬(life ∧ death)

theorem impact (l : Prop) : inherits «rabbi-yirmeyah» l False ∧ ¬inherits «rabbi-yirmeyah» l True ↔ l := by
  unfold inherits at *
  grind

theorem inseparable : ¬∃ a b : Prop → Prop, ∀ l d, inherits «rabbi-yirmeyah» l d ↔ a l ∧ b d := by
  rintro ⟨a,b,h⟩
  have u := h True False
  have v := h False True
  have w := h True True
  unfold inherits at u v w; grind

end Talmud.PairedFormula
