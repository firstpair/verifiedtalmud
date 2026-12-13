import VerifiedTalmud.Catalog

namespace Talmud.MistakenDedication
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 5:1:1.
MODELING: Model a set of otherwise effective designations with mistakes of the listed kind. Count the dedications upheld by each school, without tagging founders. -/

def shammai (predictions : Nat) (accepted : Nat) := accepted=predictions

def hillel (predictions : Nat) (errors : Nat) (accepted : Nat) := errors≤predictions ∧ accepted+errors=predictions

theorem agreement (predictions : Nat) (errors : Nat) (accepted : Nat) : errors≤predictions → ((shammai predictions accepted ∧ hillel predictions errors accepted) ↔ accepted=predictions ∧ errors=0) := by
  unfold shammai hillel at *
  grind

theorem threeExamples  : shammai 3 3 ∧ hillel 3 3 0 ∧ ¬hillel 3 3 3 := by
  unfold shammai hillel at *
  grind

end Talmud.MistakenDedication
