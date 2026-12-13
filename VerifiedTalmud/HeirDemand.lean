import VerifiedTalmud.Catalog

namespace Talmud.HeirDemand
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:8:1.
MODELING: Model only Simeon’s rule on the heirs’ power to require an oath over a ketubah. Represent a positive outstanding claim by a demand and an unpaid balance. -/

def requireOath (p : Person) (demand : Prop) (face paid : Nat) :=
 p=«shimon-bar-yochai» ∧ demand ∧ paid<face

theorem last (d : Prop) (n a : Nat) : requireOath «shimon-bar-yochai» d n a ∧ ¬requireOath «shimon-bar-yochai» d n (a+1) ↔ d ∧ n=a+1 := by
  unfold requireOath at *
  grind

theorem credit (d : Prop) (n a b : Nat) : requireOath «shimon-bar-yochai» d (n-a) b ↔ requireOath «shimon-bar-yochai» d n (a+b) := by
  unfold requireOath at *
  grind

end Talmud.HeirDemand
