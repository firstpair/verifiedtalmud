import VerifiedTalmud.Catalog

namespace Talmud.IttaiInference
open Catalog

/- SOURCE: Kiddushin 76b:16.
MODELING: Use the eligibility restriction supplied by the English explanation of Nahman’s report. Residence denotes the hypothesis explaining the epithet solely by domicile while denying eligibility. Do not infer origin from a name. -/

def testimony (p : Person) (nullified : Prop) := p=«rav-nachman-b-yaakov» ∧ nullified

def rule (nullified : Prop) (qualified : Prop) := nullified → qualified

def proposal (qualified : Prop) (residence : Prop) := residence → ¬qualified

theorem counterexample (nullified : Prop) (qualified : Prop) (residence : Prop) : testimony «rav-nachman-b-yaakov» nullified → rule nullified qualified → proposal qualified residence → ¬residence := by
  unfold testimony rule proposal at *
  grind

theorem necessaryBackground (nullified : Prop) (qualified : Prop) (residence : Prop) : testimony «rav-nachman-b-yaakov» nullified → residence → proposal qualified residence → ¬rule nullified qualified := by
  unfold testimony rule proposal at *
  grind

end Talmud.IttaiInference
