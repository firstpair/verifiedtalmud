import VerifiedTalmud.Catalog

namespace Talmud.PledgedSale
open Catalog

/- SOURCE: Bava Metzia 65b:8–9.
MODELING: Restrict to the fixed favorable price and current value alternatives for the pledged property. Test Rav Huna son of Rav Yehoshua's exclusion of Yehuda via the permission of merely possible interest. -/

def terms (fixed : Prop) (forbidden : Prop) := forbidden ↔ fixed

def permission (p : Person) (contingent : Prop) (forbidden : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (contingent → ¬forbidden)

theorem obstruction (fixed : Prop) (contingent : Prop) (forbidden : Prop) : terms fixed forbidden → (permission «rabbi-yehudah-b-ilai» contingent forbidden ↔ ¬(fixed ∧ contingent)) := by
  unfold terms permission at *
  grind

theorem changingPrice (fixed : Prop) (contingent : Prop) (forbidden : Prop) : permission «rabbi-yehudah-b-ilai» contingent forbidden → contingent → (terms fixed forbidden ↔ ¬fixed) ∧ ¬forbidden := by
  unfold terms permission at *
  grind

end Talmud.PledgedSale
