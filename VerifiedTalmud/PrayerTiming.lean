import VerifiedTalmud.Catalog

namespace Talmud.PrayerTiming
open Catalog

/- SOURCE: Rosh Hashanah 18a:4.
MODELING: Two explanations of the timing distinction, ignoring equality. Yitzhak’s benefit claim is not a guarantee of a particular result. -/

def earlier (p : Person) (petition : Nat) (sentence : Nat) := p=«rabbi-elazar-b-pedat» ∧ petition<sentence

def benefit (p : Person) (petition : Nat) (sentence : Nat) := p=«rabbi-yitzhak» ∧ (petition<sentence ∨ sentence<petition)

theorem additionalCase (petition : Nat) (sentence : Nat) : benefit «rabbi-yitzhak» petition sentence ∧ ¬earlier «rabbi-elazar-b-pedat» petition sentence ↔ sentence<petition := by
  unfold earlier benefit at *
  grind

theorem delayedPrayer (petition : Nat) (sentence : Nat) (delay : Nat) : earlier «rabbi-elazar-b-pedat» petition sentence → (benefit «rabbi-yitzhak» (petition+delay) sentence ∧ ¬earlier «rabbi-elazar-b-pedat» (petition+delay) sentence ↔ sentence-petition<delay) := by
  unfold earlier benefit at *
  grind

end Talmud.PrayerTiming
