import VerifiedTalmud.Catalog

namespace Talmud.DonagAgeObjection
open Catalog

/- SOURCE: Kiddushin 70a:16.
MODELING: Compare the proposed adult-only reading with Shmuel's explicit inclusion of both ages for this proposed service. -/

def general (p : Person) (minor : Prop) (asks : Prop) (barred : Prop) := p=«shmuel-(amora)» ∧ (asks ∧ minor → barred) ∧ (asks ∧ ¬minor → barred)

def adultOnly (minor : Prop) (asks : Prop) (barred : Prop) := barred ↔ asks ∧ ¬minor

theorem noAgeEscape (minor : Prop) (asks : Prop) (barred : Prop) : general «shmuel-(amora)» minor asks barred → asks → barred := by
  unfold general at *
  grind

theorem differenceInTheOfferedCase (minor : Prop) (asks : Prop) (barred : Prop) : general «shmuel-(amora)» minor asks barred → asks → (¬adultOnly minor asks barred ↔ minor) := by
  unfold general adultOnly at *
  grind

end Talmud.DonagAgeObjection
