import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 109b:9-10. Rabbi Elazar asks Rav which explanation underlies Rabban Gamliel’s ruling on reaching majority.
MODEL: After majority compare automatic maturation with a second reading requiring subsequent relations and effective displacement of the prior bond. This encodes the question and does not settle it.
-/
namespace Talmud.MajorityBetrothalDilemma
open Catalog

def test (v w : Person) (a r d : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rav» ∧ (a ∨ (r ∧ d))

theorem criterion (r d : Prop) :
    test «rabbi-elazar-b-pedat» «rav» True r d ∧ ¬test «rabbi-elazar-b-pedat» «rav» False r d ↔ ¬r ∨ ¬d := by
  simp [test,«rabbi-elazar-b-pedat»,«rav»] at * <;> grind

theorem boundary (a d : Prop) :
    test «rabbi-elazar-b-pedat» «rav» a True d ∧ ¬test «rabbi-elazar-b-pedat» «rav» a False d ↔ ¬a ∧ d := by
  simp [test,«rabbi-elazar-b-pedat»,«rav»] at * <;> grind

end Talmud.MajorityBetrothalDilemma
