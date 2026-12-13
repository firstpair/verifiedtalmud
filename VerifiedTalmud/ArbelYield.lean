import VerifiedTalmud.Catalog

namespace Talmud.ArbelYield
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:8:9.
MODELING: Read Hiyya bar Abba’s five listed seah yields additively per seah of grain and the present comparison as total yield below parity. Use common integral volume units. -/

def decline (p : Person) (input : Nat) (nowYield : Nat) := p=«rabbi-chiyya-b-abba» ∧ nowYield<input

theorem lostVolume (input : Nat) (nowYield : Nat) : decline «rabbi-chiyya-b-abba» input nowYield → 4*input<5*input-nowYield := by
  unfold decline at *
  grind

theorem fivefoldComparison (input : Nat) (nowYield : Nat) : decline «rabbi-chiyya-b-abba» input nowYield ↔ 5*nowYield<5*input := by
  unfold decline at *
  grind

end Talmud.ArbelYield
