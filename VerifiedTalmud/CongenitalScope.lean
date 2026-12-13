import VerifiedTalmud.Catalog

namespace Talmud.CongenitalScope
open Catalog

/- SOURCE: Yevamot 80b:9.
MODELING: The comparison with the neighboring category motivates a restriction rather than applying the unqualified exclusion to every instance. Test the proposed alignment with Akiva on this distinction alone. -/

def broad (excluded : Prop) := excluded

def limited (p : Person) (congenital : Prop) (excluded : Prop) := p=Person.akiva ∧ (excluded ↔ congenital)

theorem whichReadingDiffers (congenital : Prop) (excluded : Prop) : limited Person.akiva congenital excluded → (¬broad excluded ↔ ¬congenital) := by
  unfold broad limited at *
  grind

theorem evidenceFromTwoCases (congenital : Prop) (excluded : Prop) : limited Person.akiva congenital excluded → ∀ a b : Prop, limited Person.akiva a b → (¬(excluded ↔ b) ↔ ¬(congenital ↔ a)) := by
  unfold limited at *
  grind

end Talmud.CongenitalScope
