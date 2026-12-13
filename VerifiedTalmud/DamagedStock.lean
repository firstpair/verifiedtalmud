import VerifiedTalmud.Catalog

namespace Talmud.DamagedStock
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:3:1.
MODELING: Focus on small stock and the large nonhorse stock described in the rule. Assume Judah changes only the damaged large-stock case. A positive custom permits local small-stock sales. -/

def maySell (p : Option Person) (large damaged custom : Prop) :=
  (¬large ∧ custom) ∨ (large ∧ damaged ∧ p=some «rabbi-yehudah-b-ilai»)

theorem difference (l d c : Prop) : (maySell (some «rabbi-yehudah-b-ilai») l d c ∧ ¬maySell none l d c) ↔ l ∧ d := by
  unfold maySell at *
  grind

theorem practice (l d : Prop) : (maySell (some «rabbi-yehudah-b-ilai») l d True ∧ ¬maySell (some «rabbi-yehudah-b-ilai») l d False) ↔ ¬l := by
  unfold maySell at *
  grind

end Talmud.DamagedStock
