import VerifiedTalmud.Catalog

namespace Talmud.LikewiseQualification
open Catalog

/- SOURCE: Ketubot 4a:8–10.
MODELING: Model Rava's qualification with the Gemara's scope restriction and test the ensuing challenge from likewise. The other branch is the reported mourning case only. -/

def narrow (p : Person) (prior : Prop) (menstrual : Prop) (separate : Prop) := p=rava ∧ (separate ↔ ¬menstrual ∨ ¬prior)

def broad (prior : Prop) (separate : Prop) := separate ↔ ¬prior

theorem challengingCase (prior : Prop) (menstrual : Prop) (separate : Prop) : ¬(narrow rava prior menstrual separate ↔ broad prior separate) ↔ prior ∧ ¬menstrual := by
  unfold narrow broad at *
  grind

theorem evidenceFromContinuedSeparation (prior : Prop) (menstrual : Prop) (separate : Prop) : narrow rava prior menstrual separate → prior → (separate ↔ ¬menstrual) := by
  unfold narrow at *
  grind

end Talmud.LikewiseQualification
