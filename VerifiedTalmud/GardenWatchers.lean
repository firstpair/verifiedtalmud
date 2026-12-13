import VerifiedTalmud.Catalog
/-! 7:6:1–2. DISPUTE Compare the source of the guards’ right to eat. Separate harvested fruit from gardens and orchards. -/
namespace Talmud.GardenWatchers
open Catalog

inductive Right where | none | custom | torah deriving DecidableEq
def source (p : Person) (garden : Bool) : Right :=
  if p = «rav-huna» then if garden then .torah else .custom else if garden then .custom else .none

theorem differ (g : Bool) : source «rav-huna» g ≠ source «shmuel-(amora)» g := by cases g <;> decide

theorem matchCases (a b : Bool) :
    source «rav-huna» a = source «shmuel-(amora)» b ↔ a = false ∧ b = true := by cases a <;> cases b <;> decide

end Talmud.GardenWatchers
