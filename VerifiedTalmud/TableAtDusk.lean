import VerifiedTalmud.Catalog
/-! 85b:15–16. Map transmitted versions to the settings Rabbah supplies. This pairs reports, not an exhaustive rule of eligibility. -/
namespace Talmud.TableAtDusk
open Catalog

inductive Purpose where | courtyard | alley deriving DecidableEq
def version (p q : Person) (house : Bool) : Option Purpose :=
  if p = «shmuel-(amora)» ∧ q = «rabbah-b-nachmani» then some (if house then .courtyard else .alley) else none
theorem matchBoth : version «shmuel-(amora)» «rabbah-b-nachmani» true = some .courtyard ∧ version «shmuel-(amora)» «rabbah-b-nachmani» false = some .alley := by decide
theorem determine (x y : Bool) : version «shmuel-(amora)» «rabbah-b-nachmani» x = version «shmuel-(amora)» «rabbah-b-nachmani» y ↔ x = y := by
  cases x <;> cases y <;> decide

end Talmud.TableAtDusk
