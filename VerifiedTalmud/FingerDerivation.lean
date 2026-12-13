import VerifiedTalmud.Catalog

namespace Talmud.FingerDerivation
open Catalog

/- SOURCE: Zevachim 98a:10–11.
MODELING: Read Lakish's paired terms distributively as in the English witness, in light of the contrast with Shimon. Shimon accepts finger alone but not priesthood alone. -/

def fingerDerivation (p : Person) (finger : Prop) (priest : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (finger ∨ priest)) ∨ (p=«shimon-bar-yochai» ∧ (finger))

theorem contrast (finger : Prop) (priest : Prop) : fingerDerivation «rabbi-shimon-b-lakish» finger priest ∧ ¬fingerDerivation «shimon-bar-yochai» finger priest ↔ priest ∧ ¬finger := by
  have ne : «rabbi-shimon-b-lakish» ≠ «shimon-bar-yochai» := by decide
  unfold fingerDerivation; grind

theorem intersection (finger : Prop) (priest : Prop) : ¬fingerDerivation «rabbi-shimon-b-lakish» finger priest ∧ ¬fingerDerivation «shimon-bar-yochai» finger priest ↔ ¬finger ∧ ¬priest := by
  have ne : «rabbi-shimon-b-lakish» ≠ «shimon-bar-yochai» := by decide
  unfold fingerDerivation; grind

end Talmud.FingerDerivation
