import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 32b:3. The argument expects Rabbi Yohanan ben Nuri to reproduce Rabbi Elazar Hisma’s rejoinder under the proposed reading.
MODEL: Track availability of the same answer, expected completeness of the exchange and its actual occurrence. The inference from silence depends on completeness.
-/
namespace Talmud.MissingParallelRejoinder
open Catalog

def test (v w : Person) (a c r : Prop) := v=«rabbi-yohanan-b-nuri» ∧ w=«rabbi-elazar-hisma» ∧ (a ∧ c → r)

theorem criterion (a c : Prop) :
    test «rabbi-yohanan-b-nuri» «rabbi-elazar-hisma» a c False ∧ a ↔ a ∧ ¬c := by
  simp [test,«rabbi-yohanan-b-nuri»,«rabbi-elazar-hisma»] at * <;> grind

theorem boundary (a r : Prop) (h : test «rabbi-yohanan-b-nuri» «rabbi-elazar-hisma» a True r) (q : ¬r) :
    ¬a ∧ test «rabbi-yohanan-b-nuri» «rabbi-elazar-hisma» (¬a) False r := by
  simp [test,«rabbi-yohanan-b-nuri»,«rabbi-elazar-hisma»] at * <;> grind

end Talmud.MissingParallelRejoinder
