import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions

namespace Talmud.VisibilityObjection
open Catalog
set_option autoImplicit false

def objection (p : Person) (s l c : Prop) := p=«abaye» ∧ ((c → l) ∧ (l → s))

/-- The transmitter and the sage posing the alternative, before Abaye replies. -/
def exchange (reporter questioner : Person) :=
  reporter = «rav-adda-bar-ahava-unspecified» ∧ questioner = «rav-nachman-b-yaakov»

theorem reply (s l c : Prop) (h : objection «abaye» s l c) (k : ¬s) :
    exchange «rav-adda-bar-ahava-unspecified» «rav-nachman-b-yaakov» ∧ (¬l ∧ ¬c) := by
  refine ⟨⟨rfl,rfl⟩, ?_⟩
  unfold objection at *
  grind

theorem test (s l c : Prop) (h : objection «abaye» s l c) (k : c) : s ∧ l := by
  unfold objection at *
  grind

end Talmud.VisibilityObjection
