import VerifiedTalmud.Catalog

namespace Talmud.HolidayPreserving
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:10:5.
MODELING: Treat the final distinction about gathering as restricting the loss exception. Edible means a permitted festive use is available. The model concerns this permission alone, without inferring a general right to trade. -/

def allowed (p : Person) (edible risk prior : Prop) :=
  p = «rabbi-abba» ∧ (edible ∨ (risk ∧ prior))

theorem exception (e r b : Prop) :
    (allowed «rabbi-abba» e r b ∧ ¬e) ↔ r ∧ b ∧ ¬e := by
  unfold allowed
  grind

theorem gathering (e r : Prop) :
    (allowed «rabbi-abba» e r True ∧ ¬allowed «rabbi-abba» e r False)
      ↔ r ∧ ¬e := by
  unfold allowed
  grind

theorem lossAlone :
    ¬ ∃ test : Prop → Prop, ∀ r b, test r ↔ allowed «rabbi-abba» False r b := by
  rintro ⟨f,h⟩
  have a := (h True True).mpr ⟨rfl,.inr ⟨trivial,trivial⟩⟩
  have := (h True False).mp a
  simp [allowed] at this

end Talmud.HolidayPreserving
