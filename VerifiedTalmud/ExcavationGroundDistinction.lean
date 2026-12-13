import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 64a:7. Mar Keshisha son of Rav Hisda answers Rav Ashi by distinguishing an excavated pit from a constructed cistern.
MODEL: Among excavated cavities, classify by a separate construction stage and a shared ground condition. The first flag indicates cistern.
-/
namespace Talmud.ExcavationGroundDistinction
open Catalog

def test (v w : Person) (c g b : Prop) := v=«mar-keshisha-son-of-rav-hisda» ∧ w=«rav-ashi» ∧ (g ∧ (c ↔ b))

theorem criterion (g b : Prop) :
    (test «mar-keshisha-son-of-rav-hisda» «rav-ashi» True g b ∨ test «mar-keshisha-son-of-rav-hisda» «rav-ashi» False g b) ↔ g := by
  simp [test,«mar-keshisha-son-of-rav-hisda»,«rav-ashi»] at * <;> grind

theorem boundary (g b c : Prop) (q : test «mar-keshisha-son-of-rav-hisda» «rav-ashi» c g b) :
    test «mar-keshisha-son-of-rav-hisda» «rav-ashi» (¬c) g (¬b) ∧ ¬test «mar-keshisha-son-of-rav-hisda» «rav-ashi» (¬c) g b := by
  simp [test,«mar-keshisha-son-of-rav-hisda»,«rav-ashi»] at * <;> grind

end Talmud.ExcavationGroundDistinction
