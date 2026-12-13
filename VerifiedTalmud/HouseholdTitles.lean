import VerifiedTalmud.Catalog

namespace Talmud.HouseholdTitles
open Catalog
set_option autoImplicit false

def positions (p : Person) (w r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ w ∧ ¬r ∨ p=«rabbi-yose-b-chalafta» ∧ ¬w ∧ r

theorem pair (w r : Prop) (h : positions «rabbi-yehudah-b-ilai» w r ∨ positions «rabbi-yose-b-chalafta» w r) : (w ↔ ¬r) ∧ (r ↔ positions «rabbi-yose-b-chalafta» w r) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold positions at *
  grind

theorem mixed (w r : Prop) : (¬positions «rabbi-yehudah-b-ilai» w r ∧ ¬positions «rabbi-yose-b-chalafta» w r) ↔ (w ↔ r) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold positions at *
  grind

end Talmud.HouseholdTitles
