import VerifiedTalmud.Catalog

namespace Talmud.WineBenefit
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:4:1.
MODELING: Distinguish a common wine-use ban from extension to benefit in Meir's ruling on the stated containers. Both predicates mean prohibition. -/

def meir (p : Person) (consumption : Prop) (benefit : Prop) := p=«rabbi-meir» ∧ consumption ∧ benefit

def sages (consumption : Prop) (benefit : Prop) := consumption ∧ ¬benefit

theorem commonMinimum (consumption : Prop) (benefit : Prop) : meir «rabbi-meir» consumption benefit ∨ sages consumption benefit ↔ consumption := by
  unfold meir sages at *
  grind

theorem extendingAProhibition (consumption : Prop) (benefit : Prop) : meir «rabbi-meir» consumption benefit ∨ sages consumption benefit → ((consumption → benefit) ↔ meir «rabbi-meir» consumption benefit) ∧ ¬(meir «rabbi-meir» consumption benefit ∧ sages consumption benefit) := by
  unfold meir sages at *
  grind

end Talmud.WineBenefit
