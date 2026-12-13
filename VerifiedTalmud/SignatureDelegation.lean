import VerifiedTalmud.Catalog

namespace Talmud.SignatureDelegation
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:2:2.
MODELING: Express authorization to two intermediaries only. Model permission to proceed separately from the reservation when those delegates themselves sign. Do not infer invalidity from Rabbi’s objection. -/

def response (p : Person) (selfSigns proceed reserved : Prop) :=
 (p=rabi ∧ ¬selfSigns ∧ ¬proceed) ∨ (p=«shmuel-(amora)» ∧ proceed ∧ (selfSigns ↔ reserved))

theorem conflict (a d : Prop) : ¬(response rabi False a d ∧ response «shmuel-(amora)» False a d) := by
  have ne : rabi ≠ «shmuel-(amora)» := by decide
  unfold response; grind

theorem difference (a b d e : Prop) (h : response «shmuel-(amora)» False a d) (k : response «shmuel-(amora)» True b e) : a ∧ b ∧ ¬d ∧ e := by
  have ne : rabi ≠ «shmuel-(amora)» := by decide
  unfold response at *; grind

end Talmud.SignatureDelegation
