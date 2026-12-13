import VerifiedTalmud.Catalog

namespace Talmud.FirstMoney
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:6:2.
MODELING: Number money stages from one. Test the first-money distinction in Yehuda’s reasoning only, holding all other conditions constant. -/

def firstStage (p : Person) (exchanges : Nat) := p=«rabbi-yehudah-b-ilai» ∧ exchanges=1

theorem furtherExchanges (exchanges : Nat) (extra : Nat) : firstStage «rabbi-yehudah-b-ilai» exchanges → (firstStage «rabbi-yehudah-b-ilai» (exchanges+extra) ↔ extra=0) := by
  unfold firstStage at *
  grind

theorem cannotRestore (exchanges : Nat) (extra : Nat) : 2≤exchanges → ¬firstStage «rabbi-yehudah-b-ilai» (exchanges+extra) := by
  unfold firstStage at *
  grind

end Talmud.FirstMoney
