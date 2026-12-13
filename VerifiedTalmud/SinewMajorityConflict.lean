import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 76b:2. Rav Zevid and Mar bar Rav Ashi give different force to majorities of structure and number.
MODEL: Let b record retention of the thick strand and x the number of thin strands remaining. Count the thick strand as the structural majority. Model the two approaches as requiring both majorities or either.
-/
namespace Talmud.SinewMajorityConflict
open Catalog

def test (v : Person) (b : Prop) (x : Nat) := x≤2 ∧ ((v=«rav-zevid» ∧ b ∧ 1≤x) ∨ (v=«mar-b-rav-ashi» ∧ (b ∨ x=2)))

theorem criterion (b : Prop) (x : Nat) :
    test «mar-b-rav-ashi» b x ∧ ¬test «rav-zevid» b x ↔ b ∧ x=0 ∨ ¬b ∧ x=2 := by
  simp [test,«rav-zevid»,«mar-b-rav-ashi»] at * <;> grind

theorem boundary (b : Prop) (x : Nat) (q : x≤2) :
    (test «rav-zevid» b x ↔ ¬test «mar-b-rav-ashi» (¬b) (2-x)) ∧ (test «mar-b-rav-ashi» b x ↔ ¬test «rav-zevid» (¬b) (2-x)) := by
  simp [test,«rav-zevid»,«mar-b-rav-ashi»] at * <;> grind

end Talmud.SinewMajorityConflict
