import VerifiedTalmud.Catalog

namespace Talmud.UnnoticedDefilement
open Catalog

/- SOURCE: Shevuot 2a:8.
MODELING: Restrict to defilement unknown at both endpoints. Test the two proposed means of atonement for this class only. -/

def unnoticedDefilement (p : Person) (festival : Prop) (newMoon : Prop) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (festival ∨ newMoon)) ∨ (p=«shimon-bar-yochai» ∧ (festival))

theorem contrast (festival : Prop) (newMoon : Prop) : unnoticedDefilement «rabbi-yehudah-b-ilai» festival newMoon ∧ ¬unnoticedDefilement «shimon-bar-yochai» festival newMoon ↔ newMoon ∧ ¬festival := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold unnoticedDefilement; grind

theorem intersection (festival : Prop) (newMoon : Prop) : unnoticedDefilement «rabbi-yehudah-b-ilai» festival newMoon ∧ unnoticedDefilement «shimon-bar-yochai» festival newMoon ↔ festival := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold unnoticedDefilement; grind

end Talmud.UnnoticedDefilement
