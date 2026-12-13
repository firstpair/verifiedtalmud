import VerifiedTalmud.Catalog

namespace Talmud.DistinguishedContract
open Catalog

/- SOURCE: Ketubot 12b:2–4.
MODELING: In Shmuel’s extension compare entitlement to adopt the priestly custom with a narrower rule requiring some priestly connection. Restrict to families choosing it. -/

def distinguishedContract (p : Person) (distinguished : Prop) (priestly : Prop) := p=«shmuel-(amora)» ∧ (priestly ∨ distinguished)

theorem criterion (distinguished : Prop) (priestly : Prop) : distinguishedContract «shmuel-(amora)» distinguished priestly ∧ ¬priestly ↔ distinguished ∧ ¬priestly := by
  unfold distinguishedContract at *
  grind

theorem consequence (distinguished : Prop) : (distinguishedContract «shmuel-(amora)» distinguished True ↔ distinguishedContract «shmuel-(amora)» distinguished False) ↔ distinguished := by
  unfold distinguishedContract at *
  grind

end Talmud.DistinguishedContract
