import VerifiedTalmud.Catalog

namespace Talmud.SidonCart
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:5:2.
MODELING: Use the reported distance as a strict bound in mil. Contrast a hypothetical absolute limit with a possible exception for this route. No general permission is inferred. -/

def caseRule (distance : Nat) (approved : Prop) (route : Prop) := 4<distance ∧ approved ∧ route

def cap (distance : Nat) (approved : Prop) := approved → distance≤4

def exception (distance : Nat) (approved : Prop) (route : Prop) := approved → distance≤4 ∨ route

theorem counterexample (distance : Nat) (approved : Prop) (route : Prop) : caseRule distance approved route → ¬cap distance approved ∧ exception distance approved route := by
  unfold caseRule cap exception at *
  grind

theorem exceptionRequired (distance : Nat) (approved : Prop) (route : Prop) : caseRule distance approved route → ∀ b : Prop, (approved → distance≤4 ∨ b) ↔ b := by
  unfold caseRule at *
  grind

end Talmud.SidonCart
