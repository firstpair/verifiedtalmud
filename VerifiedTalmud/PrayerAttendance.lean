import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:6:7. Rav Hisda attributes repetition to inattention. Ada of Caesarea reports Johanan's further condition that the listener attend from the start.
MODEL: conjunction of those conditions for the prayer accompanying shofar, assuming all other requirements.
-/
namespace Talmud.PrayerAttendance
open Catalog

def condition (v : Person) (present intent : Prop) :=
  (v = «rav-chisda» ∧ intent) ∨ (v = «rebbi-ada-from-caesarea» ∧ present)

def throughReader (p i : Prop) :=
  condition «rav-chisda» p i ∧ condition «rebbi-ada-from-caesarea» p i

theorem attentionOnly (p i : Prop) :
    (condition «rav-chisda» p i ∧ ¬throughReader p i) ↔ i ∧ ¬p := by
  simp [throughReader,condition,«rav-chisda»,«rebbi-ada-from-caesarea»]
  grind

theorem diagnose (p i : Prop) :
    (condition «rebbi-ada-from-caesarea» p i ∧ ¬throughReader p i) ↔
    (¬i ∧ throughReader p True) := by
  simp [throughReader,condition,«rav-chisda»,«rebbi-ada-from-caesarea»]
  grind

theorem repetitionAlone :
    ¬ ∃ f : Prop → Prop, ∀ p i, f (¬ throughReader p i) ↔ i := by
  rintro ⟨f,h⟩
  have a := h False True
  have b := h True False
  simp [throughReader,condition,«rav-chisda»,«rebbi-ada-from-caesarea»] at a b
  grind

end Talmud.PrayerAttendance
