import VerifiedTalmud.Catalog

namespace Talmud.RelativeAdmission
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:4:1–2.
MODELING: Focus on acceptance of the other party’s father. Apply Shmuel’s qualification to the bar on retraction before three, taking the transfer clause as printed. Distinguish this construction from Meir’s unrestricted permission. Do not resolve the subsequent wording. -/

def retract (p : Person) (n : Nat) (transfer : Prop) :=
  p = «rabbi-meir» ∨ (p = «shmuel-(amora)» ∧ (n=2 ∨ transfer))

theorem conflict (n : Nat) (hn : n=2 ∨ n=3) (t : Prop) :
    (retract «rabbi-meir» n t ∧ ¬retract «shmuel-(amora)» n t) ↔ n=3 ∧ ¬t := by
  have e : «shmuel-(amora)» ≠ «rabbi-meir» := by decide
  unfold retract
  grind

theorem significance (n : Nat) :
    (∀ t, retract «shmuel-(amora)» n t) ↔ n=2 := by
  have e : «shmuel-(amora)» ≠ «rabbi-meir» := by decide
  constructor
  · intro h
    have a := h False
    unfold retract at *
    grind
  · unfold retract
    grind

end Talmud.RelativeAdmission
