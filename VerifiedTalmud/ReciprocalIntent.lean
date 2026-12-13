import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 7:3:4. Abba bar Zamina and Zeira on the blessing and Amen. Tanhum bar Jeremiah invokes the unintentional speaker.
MODEL: Test the speaker's intention in each direction. No other fulfillment condition is decided.
-/
namespace Talmud.ReciprocalIntent
open Catalog

def intends (speaker : Person) (blessing amen : Prop) :=
  if speaker = «rebbi-abba-b-zamina» then blessing else amen

theorem reciprocal (b a : Prop) :
    (intends «rebbi-abba-b-zamina» b a ∧ intends «rav-zera» b a) ↔ b ∧ a := by
  simp [intends, «rebbi-abba-b-zamina», «rav-zera»]

theorem unilateral (b a : Prop) :
    (¬ (intends «rebbi-abba-b-zamina» b a ↔ intends «rav-zera» b a)) ↔
    ((b ∧ ¬ a) ∨ (a ∧ ¬ b)) := by
  simp [intends, «rebbi-abba-b-zamina», «rav-zera»]; grind

theorem insufficiency :
    ¬ ∀ b a, intends «rebbi-abba-b-zamina» b a → intends «rav-zera» b a := by
  intro h
  simpa [intends, «rebbi-abba-b-zamina», «rav-zera»] using h True False

end Talmud.ReciprocalIntent
