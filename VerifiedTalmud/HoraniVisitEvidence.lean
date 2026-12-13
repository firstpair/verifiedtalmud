import VerifiedTalmud.Catalog

namespace Talmud.HoraniVisitEvidence
open Catalog

/- SOURCE: Sukkah 28a:8.
MODELING: Model the two accounts of Yohanan the Horani's visit. Practice denotes the shared head and majority placement with the table inside the house. Distinguish silence and express correction. -/

def incident (p : Person) (practice : Prop) := p=«rabbi-yochanan-hachorani» ∧ practice

def support (practice : Prop) (silent : Prop) (rebuked : Prop) := practice ∧ silent ∧ ¬rebuked

def reply (practice : Prop) (silent : Prop) (rebuked : Prop) := practice ∧ rebuked ∧ ¬silent

theorem missingPremise (practice : Prop) : incident «rabbi-yochanan-hachorani» practice → support practice True False ∧ reply practice False True := by
  unfold incident support reply at *
  grind

theorem conflictLocus (practice : Prop) (silent : Prop) (rebuked : Prop) : (support practice silent rebuked ∨ reply practice silent rebuked) → (support practice silent rebuked ↔ silent) ∧ (reply practice silent rebuked ↔ ¬silent) ∧ incident «rabbi-yochanan-hachorani» practice := by
  unfold incident support reply at *
  grind

end Talmud.HoraniVisitEvidence
