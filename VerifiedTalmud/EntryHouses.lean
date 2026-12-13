import VerifiedTalmud.Catalog

namespace Talmud.EntryHouses
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:7:1–2.
MODELING: Both locate the Mishnah at entry. Test the final answer distinguishing ordinary cancellation and structural dismantling on the stipulated forbidden houses. -/

def releaseHouse (p : Person) (entry cancelled stripped : Prop) :=
 (p=rav ∨ p=«rabbi-yochanan-b-napacha») ∧ (stripped ∨ (¬entry ∧ cancelled))

theorem splitCase (c s : Prop) : releaseHouse rav False c s ∧ ¬releaseHouse «rabbi-yochanan-b-napacha» True c s ↔ c ∧ ¬s := by
  unfold releaseHouse at *
  grind

theorem robust (s : Prop) : (∀ e c, releaseHouse «rabbi-yochanan-b-napacha» e c s) ↔ s := by
  unfold releaseHouse at *
  constructor
  · intro h; have a := h True True; grind
  · grind

end Talmud.EntryHouses
