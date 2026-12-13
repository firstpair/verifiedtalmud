import VerifiedTalmud.Catalog

namespace Talmud.FirstlingDispute
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:10.
MODELING: Compare the two stated extremes with the sages’ conditional allowance. Use the Hebrew condition of no blemish, leaving intention aside. -/

def strict (p : Person) (permitted : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬permitted

def lenient (p : Person) (permitted : Prop) := p=«shimon-bar-yochai» ∧ permitted

def middle (blemish : Prop) (permitted : Prop) := permitted ↔ ¬blemish

theorem twoAlignments (blemish : Prop) (permitted : Prop) : middle blemish permitted → (strict «rabbi-yehudah-b-ilai» permitted ↔ blemish) ∧ (lenient «shimon-bar-yochai» permitted ↔ ¬blemish) := by
  unfold strict lenient middle at *
  grind

theorem changingCondition (permitted : Prop) : (strict «rabbi-yehudah-b-ilai» permitted ∨ lenient «shimon-bar-yochai» permitted) ∧ ¬(middle True permitted ∧ middle False permitted) := by
  unfold strict lenient middle at *
  grind

end Talmud.FirstlingDispute
