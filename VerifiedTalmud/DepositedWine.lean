import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DepositedWine
open Catalog

/- SOURCE: Avodah Zarah 61b:8–12.
MODELING: Two reports in Zeiri’s name about Shimon ben Elazar’s ruling. Hold the unsupervised wine case fixed. Compare the owner’s premises with another gentile’s premises only. -/

def forbids (p : Person) (owner : Prop) (other : Prop) :=
 (p=«rav-yehudah-b-yechezkel» ∧ (owner)) ∨ (p=«rav-nachman-b-yaakov» ∧ (owner ∨ other))

def tradition (speaker : Person) := if speaker = «rav-yehudah-b-yechezkel» ∨ speaker = «rav-nachman-b-yaakov» then some («zeiri»,«rabbi-shimon-b-elazar») else none

theorem contrast (owner : Prop) (other : Prop) : (tradition «rav-yehudah-b-yechezkel» = some («zeiri»,«rabbi-shimon-b-elazar») ∧ tradition «rav-nachman-b-yaakov» = some («zeiri»,«rabbi-shimon-b-elazar»)) ∧
    (forbids «rav-nachman-b-yaakov» owner other ∧ ¬forbids «rav-yehudah-b-yechezkel» owner other ↔ other ∧ ¬owner) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  unfold forbids; grind

theorem intersection (owner : Prop) (other : Prop) : (tradition «rav-yehudah-b-yechezkel» = some («zeiri»,«rabbi-shimon-b-elazar») ∧ tradition «rav-nachman-b-yaakov» = some («zeiri»,«rabbi-shimon-b-elazar»)) ∧
    (forbids «rav-yehudah-b-yechezkel» owner other ∧ forbids «rav-nachman-b-yaakov» owner other ↔ owner) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  unfold forbids; grind

end Talmud.DepositedWine
