import VerifiedTalmud.Catalog

namespace Talmud.ScrollSewingScope
open Catalog

/- SOURCE: Makkot 11a:7–8.
MODELING: Compare the material-only and full sewing analogies for otherwise acceptable scrolls with either sinew or linen sewing. No verdict is assigned to either named disputant. -/

def material (admissible : Prop) := admissible

def full (admissible : Prop) (linen : Prop) := admissible ∧ ¬linen

theorem separatingCase (admissible : Prop) (linen : Prop) : ¬(material admissible ↔ full admissible linen) ↔ admissible ∧ linen := by
  unfold material full at *
  grind

theorem sharedFailure (admissible : Prop) (linen : Prop) : ¬linen → (¬material admissible ∨ ¬full admissible linen ↔ ¬admissible) := by
  unfold material full at *
  grind

end Talmud.ScrollSewingScope
