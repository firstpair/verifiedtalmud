import VerifiedTalmud.Catalog

namespace Talmud.FestivalVisibility
open Catalog

/- SOURCE: Moed Katan 14a:6–7.
MODELING: Zeira asks whether compulsion suffices despite lack of outward evidence. Abaye’s analogy with decorated cakes tests the visible distinction. Passing the test gives no general permission. -/

def survives (p : Person) (forced evident : Prop) := p=abaye ∧ forced ∧ evident

theorem gap (f e : Prop) : f ∧ ¬survives abaye f e ↔ f ∧ ¬e := by
  unfold survives at *
  grind

theorem material (f : Prop) : (survives abaye f True ↔ survives abaye f False) ↔ ¬f := by
  unfold survives at *
  grind

end Talmud.FestivalVisibility
