import VerifiedTalmud.Catalog

namespace Talmud.BetrothalDoubt
open Catalog

/- SOURCE: Yevamot 92b:1–2.
MODELING: Distinguish an exhaustive reading of the verse as ineffective betrothal from Shmuel's uncertainty between that and a prohibition alone. Barred denotes the latter reading remaining live. Test a precautionary bill for possible effect. -/

def certainty (p : Person) (barred : Prop) (ineffective : Prop) := p=rav ∧ ineffective ∧ ¬barred

def doubt (p : Person) (barred : Prop) (ineffective : Prop) := p=«shmuel-(amora)» ∧ ineffective ∧ barred

def precaution (barred : Prop) (possibleEffect : Prop) (requireBill : Prop) := (possibleEffect ↔ barred) ∧ (requireBill ↔ possibleEffect)

theorem discriminatingProcedure (barred : Prop) (ineffective : Prop) (possibleEffect : Prop) (requireBill : Prop) : precaution barred possibleEffect requireBill → certainty rav barred ineffective ∨ doubt «shmuel-(amora)» barred ineffective → (requireBill ↔ doubt «shmuel-(amora)» barred ineffective) := by
  unfold certainty doubt precaution at *
  grind

theorem noProofOfEffectiveBetrothal (barred : Prop) (ineffective : Prop) (possibleEffect : Prop) (requireBill : Prop) : precaution barred possibleEffect requireBill → requireBill → ineffective → doubt «shmuel-(amora)» barred ineffective ∧ ¬certainty rav barred ineffective := by
  unfold certainty doubt precaution at *
  grind

end Talmud.BetrothalDoubt
