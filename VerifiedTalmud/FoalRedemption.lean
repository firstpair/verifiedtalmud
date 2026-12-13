import VerifiedTalmud.Catalog

namespace Talmud.FoalRedemption
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:8:2.
MODELING: Compare the two reported positions on betrothal with the living firstling and on redemption without the owner’s knowledge. The conjunction of these tests is analytical, not a chronological sequence. -/

def accepts (p : Person) (redemption : Prop) :=
  (p=«rabbi-elazar-b-pedat» ∧ ¬redemption) ∨ (p=«rabbi-yochanan-b-napacha» ∧ redemption)

theorem opposite (r : Prop) : accepts «rabbi-elazar-b-pedat» r ↔ ¬accepts «rabbi-yochanan-b-napacha» r := by
  have h : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold accepts
  grind

theorem recover (r s : Prop) : (accepts «rabbi-elazar-b-pedat» r ↔ accepts «rabbi-yochanan-b-napacha» s) ↔ (r ↔ ¬s) := by
  have h : «rabbi-elazar-b-pedat» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold accepts
  grind

end Talmud.FoalRedemption
