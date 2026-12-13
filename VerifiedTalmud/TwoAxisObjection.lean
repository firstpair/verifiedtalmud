import VerifiedTalmud.Catalog

namespace Talmud.TwoAxisObjection
open Catalog

/- SOURCE: Pesachim 73b:9–11.
MODELING: Pappa's proposed identification with Eliezer explains intrinsic invalidity but conflicts with the exemption. The alternative combines Yosef ben Honai's intrinsic defect with Joshua's exemption. Test only the two reported features. -/

def proposal (p : Person) (intrinsic : Prop) (exempt : Prop) := p=Person.eliezer ∧ intrinsic ∧ ¬exempt

def exemption (p : Person) (exempt : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ exempt

theorem distinctEvidence (intrinsic : Prop) (exempt : Prop) : intrinsic → ((proposal Person.eliezer intrinsic exempt ↔ ¬exempt) ∧ ((intrinsic ∧ exemption «rabbi-yehoshua-b-hananyah» exempt) ↔ exempt)) := by
  unfold proposal exemption at *
  grind

theorem noIdentificationByDefectAlone (intrinsic : Prop) (exempt : Prop) : (proposal Person.eliezer intrinsic exempt ∨ (intrinsic ∧ exemption «rabbi-yehoshua-b-hananyah» exempt) ↔ intrinsic) ∧ ¬(proposal Person.eliezer intrinsic exempt ∧ exemption «rabbi-yehoshua-b-hananyah» exempt) := by
  unfold proposal exemption at *
  grind

end Talmud.TwoAxisObjection
