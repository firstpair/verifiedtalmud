import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:1:15. Rabbi Samuel bar Nahman distinguishes an announced benefit from a threat that may be withdrawn.
MODEL: Record announcement a, benefit b and fulfillment f. Treat the adverse reading as allowing nonfulfillment rather than compelling it. Do not impose a converse.
-/
namespace Talmud.BenefitThreatAsymmetry
open Catalog

def test (v : Person) (a b f : Prop) := v=«rabbi-shmuel-b-nahmani» ∧ ((a ∧ b → f))

theorem criterion (a b : Prop) :
    test «rabbi-shmuel-b-nahmani» a b False ∧ test «rabbi-shmuel-b-nahmani» a b True ↔ ¬a ∨ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b f : Prop) :
    test «rabbi-shmuel-b-nahmani» True b f ∧ ¬test «rabbi-shmuel-b-nahmani» True (¬b) f ↔ ¬b ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.BenefitThreatAsymmetry
