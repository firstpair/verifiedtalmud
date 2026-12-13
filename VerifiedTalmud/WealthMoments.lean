import VerifiedTalmud.Catalog

namespace Talmud.WealthMoments
open Catalog

/- SOURCE: Arakhin 17b:11–12.
MODELING: Compare the two wealth snapshots only. Treat wealth as binary at each stage. The separate bird proposal stays outside the comparison. -/

def wealthy (p : Person) sin (guilt : Prop) :=
 (p=«shimon-bar-yochai» ∧ (sin)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (guilt))

theorem contrast sin (guilt : Prop) : wealthy «shimon-bar-yochai» sin guilt ∧ ¬wealthy «rabbi-yehudah-b-ilai» sin guilt ↔ sin ∧ ¬guilt := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold wealthy; grind

theorem intersection sin (guilt : Prop) : (wealthy «shimon-bar-yochai» sin guilt ↔ wealthy «rabbi-yehudah-b-ilai» sin guilt) ↔ (sin ↔ guilt) := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold wealthy; grind

end Talmud.WealthMoments
