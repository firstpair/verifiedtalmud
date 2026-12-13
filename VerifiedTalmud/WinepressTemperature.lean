import VerifiedTalmud.Catalog

namespace Talmud.WinepressTemperature
open Catalog

/- SOURCE: Shabbat 11b:4.
MODELING: Compare Rabbi Meir's exemption in both settings with the Sages' temperature distinction in the cited winepress case. Treat hot and cold as exhaustive. -/

def meir (p : Person) (liable : Prop) := p=«rabbi-meir» ∧ ¬liable

def sages (hot : Prop) (liable : Prop) := liable ↔ hot

theorem whenPracticeAgrees (hot : Prop) (liable : Prop) : meir «rabbi-meir» liable ∧ sages hot liable ↔ ¬hot ∧ ¬liable := by
  unfold meir sages at *
  grind

theorem diagnosticReversal (hot : Prop) (liable : Prop) : meir «rabbi-meir» liable → sages hot liable → sages (¬hot) (¬liable) ∧ ¬sages (¬hot) liable := by
  unfold meir sages at *
  grind

end Talmud.WinepressTemperature
