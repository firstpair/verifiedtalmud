import VerifiedTalmud.Catalog

namespace Talmud.InterveningWeekdays
open Catalog

/- SOURCE: Keritot 17a:12–13.
MODELING: Rav Hisda frames the question in terms of awareness between Sabbaths. Count a single recurring kind with a possible division at each intervening gap. Leave the question open. -/

def record (p : Person) (sabbaths : Nat) (gaps : Nat) (charges : Nat) := p=«rav-chisda» ∧ 0<sabbaths ∧ gaps<sabbaths ∧ charges=gaps+1

theorem maximumCount (sabbaths : Nat) (gaps : Nat) (charges : Nat) : record «rav-chisda» sabbaths gaps charges → charges≤sabbaths ∧ (charges=sabbaths ↔ gaps+1=sabbaths) := by
  unfold record at *
  grind

theorem undividedLapse (sabbaths : Nat) (gaps : Nat) (charges : Nat) : record «rav-chisda» sabbaths gaps charges → (charges=1 ↔ gaps=0) := by
  unfold record at *
  grind

end Talmud.InterveningWeekdays
