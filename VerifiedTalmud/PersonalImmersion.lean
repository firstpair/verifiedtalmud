import VerifiedTalmud.Catalog

namespace Talmud.PersonalImmersion
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:4:4.
MODELING: Compare the sick-person branch after the specified pouring with Judah’s forty-seah reading for both uses. Track immersion separately from pouring. -/

def personal (volume : Nat) (poured : Prop) := poured ∨ 40≤volume

def publicTest (volume : Nat) := 40≤volume

def uniform (p : Person) (volume : Nat) := p=«rabbi-yehudah-b-ilai» ∧ 40≤volume

theorem privateGain (volume : Nat) (poured : Prop) : personal volume poured ∧ ¬uniform «rabbi-yehudah-b-ilai» volume ↔ poured ∧ volume<40 := by
  unfold personal uniform at *
  grind

theorem combinedStatus (volume : Nat) (poured : Prop) : personal volume poured ∧ publicTest volume ↔ uniform «rabbi-yehudah-b-ilai» volume := by
  unfold personal publicTest uniform at *
  grind

end Talmud.PersonalImmersion
