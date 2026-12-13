import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 95a:18-20. Rav Ashi infers a separate roof-edge rationale for Rabbi Yehuda from the additional alleyway clause.
MODEL: Assume the two candidate grounds exhaust the explanation, that the alley uses two walls, and that furthermore signals a distinct reason when treated as probative. Test compatibility of roof r and two walls t as first explanations.
-/
namespace Talmud.FurthermoreRoofArgument
open Catalog

def test (v w : Person) (p r t : Prop) := v=«rav-ashi» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((r ∨ t) ∧ ¬(r ∧ t) ∧ (p → ¬t))

theorem criterion (r t : Prop) :
    test «rav-ashi» «rabbi-yehudah-b-ilai» True r t ↔ r ∧ ¬t := by
  simp [test,«rav-ashi»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (r t : Prop) :
    test «rav-ashi» «rabbi-yehudah-b-ilai» False r t ∧ ¬test «rav-ashi» «rabbi-yehudah-b-ilai» True r t ↔ ¬r ∧ t := by
  simp [test,«rav-ashi»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.FurthermoreRoofArgument
