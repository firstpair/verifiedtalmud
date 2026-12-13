import VerifiedTalmud.Catalog

namespace Talmud.DepositedWine
open Catalog

/- SOURCE: Avodah Zarah 61b:8–12.
MODELING: Two reports in Zeiri’s name about Shimon ben Elazar’s ruling. Hold the unsupervised wine case fixed. Compare the owner’s premises with another gentile’s premises only. -/

def forbids (p : Person) (owner : Prop) (other : Prop) :=
 (p=«rav-yehudah-b-yechezkel» ∧ (owner)) ∨ (p=«rav-nachman-b-yaakov» ∧ (owner ∨ other))

theorem contrast (owner : Prop) (other : Prop) : forbids «rav-nachman-b-yaakov» owner other ∧ ¬forbids «rav-yehudah-b-yechezkel» owner other ↔ other ∧ ¬owner := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  unfold forbids; grind

theorem intersection (owner : Prop) (other : Prop) : forbids «rav-yehudah-b-yechezkel» owner other ∧ forbids «rav-nachman-b-yaakov» owner other ↔ owner := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  unfold forbids; grind

end Talmud.DepositedWine
