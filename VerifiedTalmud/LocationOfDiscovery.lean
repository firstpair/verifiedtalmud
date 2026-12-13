import VerifiedTalmud.Catalog

namespace Talmud.LocationOfDiscovery
open Catalog

/- SOURCE: Chullin 12a:11–13.
MODELING: Use Nahman's reconciliation. Discard means the presumption of domestic disposal. A market heap is distinct from a domestic one. The expert majority is held fixed. -/

def permitted (p : Person) (marketHeap : Prop) (houseHeap : Prop) (discard : Prop) := p=«rav-nahman-b-yitzhak» ∧ ¬marketHeap ∧ ¬(houseHeap ∧ discard)

theorem sourceOfDisagreement (marketHeap : Prop) (houseHeap : Prop) : ¬(permitted «rav-nahman-b-yitzhak» marketHeap houseHeap True ↔ permitted «rav-nahman-b-yitzhak» marketHeap houseHeap False) ↔ houseHeap ∧ ¬marketHeap := by
  unfold permitted at *
  grind

theorem exclusionUnderEitherView (marketHeap : Prop) (houseHeap : Prop) : (¬permitted «rav-nahman-b-yitzhak» marketHeap houseHeap True ∧ ¬permitted «rav-nahman-b-yitzhak» marketHeap houseHeap False) ↔ marketHeap := by
  unfold permitted at *
  grind

end Talmud.LocationOfDiscovery
