import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 3:3:11. Rabbi Hila and Rabbi Yaakov bar Idi rise and are met with two objections.
MODEL: Test a defense of the conduct requiring both elder status and avoidance of the Torah objection. This formalizes the force of the objections, not the two rabbis’ motives.
-/
namespace Talmud.StandingTwoObjections
open Catalog

def test (v w : Person) (e t : Prop) := v=«rabbi-ila-jerusalem» ∧ w=«rabbi-yaakov-b-idi» ∧ (e ∧ ¬t)

theorem criterion (e t : Prop) :
    ¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» True t ∧ ¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» e False ↔ ¬e ∧ t := by
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yaakov-b-idi»] at * <;> grind

theorem boundary (e t : Prop) (_h : ¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» e t) :
    test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» (¬e) (¬t) ↔ ¬e ∧ t := by
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yaakov-b-idi»] at * <;> grind

end Talmud.StandingTwoObjections
