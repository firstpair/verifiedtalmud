import VerifiedTalmud.Catalog

namespace Talmud.IncenseRemainder
open Catalog

/- SOURCE: Menachot 11b:2–3.
MODELING: Compare Judah and Shimon in Yohanan's three-way report. Both require a full initial handful. Count remaining grains, without fixing a handful’s size. -/

def incenseRemainder (p : Person) (full : Prop) (grains : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (full ∧ 2≤grains)) ∨ (p=«shimon-bar-yochai» ∧ (full ∧ 1≤grains))

theorem contrast (full : Prop) (grains : Nat) : incenseRemainder «shimon-bar-yochai» full grains ∧ ¬incenseRemainder «rabbi-yehudah-b-ilai» full grains ↔ full ∧ grains=1 := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold incenseRemainder; grind

theorem intersection (full : Prop) (grains : Nat) : ¬incenseRemainder «rabbi-yehudah-b-ilai» full grains ∧ ¬incenseRemainder «shimon-bar-yochai» full grains ↔ ¬full ∨ grains=0 := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold incenseRemainder; grind

end Talmud.IncenseRemainder
