import VerifiedTalmud.Catalog

namespace Talmud.RegionalPresence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:2:1–2.
MODELING: Model only the two appeals to an alternate available source. Judah answers with Sepphoris when Tiberias has run out. Yose counts guarded produce in addition to abandoned produce. A witness of availability is not proof of actual provenance. -/

def available (p : Person) (ordinary alternative : Prop) :=
  ordinary ∨ (alternative ∧ (p=«rabbi-yehudah-b-ilai» ∨ p=«rabbi-yose-b-chalafta»))

theorem parallel (t s a g : Prop) (ht : ¬t) (ha : ¬a) :
    (available «rabbi-yehudah-b-ilai» t s ↔ available «rabbi-yose-b-chalafta» a g) ↔ (s ↔ g) := by
  simp [available,ht,ha]

theorem decisive (a g : Prop) :
    (available «rabbi-yose-b-chalafta» a g ∧ ¬a) ↔ ¬a ∧ g := by
  unfold available
  grind

theorem provenance :
    ¬∃ f : Prop → Prop, ∀ t s, f (available «rabbi-yehudah-b-ilai» t s) ↔ t := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False True
  simp [available] at a b
  contradiction

end Talmud.RegionalPresence
