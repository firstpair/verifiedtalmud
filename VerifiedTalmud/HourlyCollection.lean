import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 111a:5-8. Rav and Shmuel parallel Judah and Shimon over an hourly worker finishing at night.
MODEL: Count eligible periods from completion, zero denoting the remainder of the current day or night and one the following period.
-/
namespace Talmud.HourlyCollection
open Catalog

def eligible (v : Person) (night : Bool) (period : Nat) :=
  period=0 ∨ (night=true ∧ period=1 ∧ (v=«shmuel-(amora)» ∨ v=«shimon-bar-yochai»))

theorem test (n : Bool) (p : Nat) :
    eligible «shmuel-(amora)» n p ∧ ¬eligible «rav» n p ↔ n=true ∧ p=1 := by
  simp [eligible,«shmuel-(amora)»,«rav»,«shimon-bar-yochai»]; grind

theorem parallel (n : Bool) (p : Nat) :
    (eligible «rav» n p ↔ eligible «rabbi-yehudah-b-ilai» n p) ∧ (eligible «shmuel-(amora)» n p ↔ eligible «shimon-bar-yochai» n p) := by
  simp [eligible,«shmuel-(amora)»,«rav»,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»]

end Talmud.HourlyCollection
