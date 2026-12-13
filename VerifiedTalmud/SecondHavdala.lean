import VerifiedTalmud.Catalog

namespace Talmud.SecondHavdala
open Catalog

/- SOURCE: Berakhot 33a:28.
MODELING: Rabbah and Yosef’s shared conditional obligation. Distinguish incurring the cup duty from fulfilling it. -/

def rule (p : Person) (prayed : Prop) (cupDue : Prop) := (p=«rav-yosef-b-chiyya» ∨ p=«rabbah-b-nachmani») ∧ (prayed → cupDue)

def outstanding (cupDue : Prop) (cupDone : Prop) := cupDue ∧ ¬cupDone

theorem noAutomaticDischarge (prayed : Prop) (cupDue : Prop) (cupDone : Prop) : rule «rav-yosef-b-chiyya» prayed cupDue → prayed → (¬outstanding cupDue cupDone ↔ cupDone) := by
  unfold rule outstanding at *
  grind

theorem converseOpen (prayed : Prop) : ¬prayed → rule «rabbah-b-nachmani» prayed True ∧ rule «rabbah-b-nachmani» prayed False := by
  unfold rule at *
  grind

end Talmud.SecondHavdala
