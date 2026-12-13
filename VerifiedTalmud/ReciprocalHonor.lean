import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalHonor
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:10:5.
MODELING: Use Crispus’s report with the accompanying parable as an illustration. Test repayment in kind on the specific route involving the prefect carrying the litter. -/

def route (p : Person) (permitted : Prop) (carries : Prop) (reciprocated : Prop) := p=«rebbi-crispus» ∧ (reciprocated → carries) ∧ (carries → permitted)

theorem gatekeepingImplication (permitted : Prop) (carries : Prop) (reciprocated : Prop) : route «rebbi-crispus» permitted carries reciprocated → reciprocated → permitted := by
  unfold route at *
  grind

theorem noInevitability  : route «rebbi-crispus» True True False ∧ route «rebbi-crispus» True True True := by
  unfold route at *
  grind

end Talmud.ReciprocalHonor
