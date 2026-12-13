import VerifiedTalmud.Catalog

namespace Talmud.JoyAtNight
open Catalog

/- SOURCE: Pesachim 71a:9–11.
MODELING: Ravin transmits Eleazar’s permission to use a prior offering for rejoicing. The answer about nights distinguishes eligibility of the offering from the temporal obligation. Use prior rejoicing as the criterion for the two nights compared. -/

def useForJoy (p : Person) (eve current : Prop) :=
  current ∨ (p=«rabbi-elazar-b-pedat» ∧ eve)
def covers (p : Person) (preceding eve current : Prop) :=
  preceding ∧ useForJoy p eve current

theorem blocked (p e c : Prop) :
    (useForJoy «rabbi-elazar-b-pedat» e c ∧ ¬covers «rabbi-elazar-b-pedat» p e c)
    ↔ ¬p ∧ (e ∨ c) := by
  unfold covers useForJoy
  grind

theorem priorEffect (p c : Prop) :
    (covers «rabbi-elazar-b-pedat» p True c ∧ ¬covers «rabbi-elazar-b-pedat» p False c)
    ↔ p ∧ ¬c := by
  unfold covers useForJoy
  grind

theorem exclusion :
    ¬∃ f : Prop → Prop, ∀ e, f (covers «rabbi-elazar-b-pedat» False e False) ↔ e := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  simp [covers] at a b
  contradiction

end Talmud.JoyAtNight
