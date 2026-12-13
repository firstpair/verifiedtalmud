import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 46a:15-19. Hezekiah’s egg question cannot by itself settle which view his family took on detached stones.
MODEL: Test whether the question presupposes permission without erection. Distinguish completed worship by the erector from the alternative involving another worshipper. The second reading leaves the stone position free.
-/
namespace Talmud.ErectedEggAmbiguity
open Catalog

def test (v : Person) (a p : Prop) := v=«hizkiyah-b-hiyya» ∧ ((a → p))

theorem criterion (a p : Prop) (h : test «hizkiyah-b-hiyya» a p) (k : ¬p) :
    ¬a ∧ test «hizkiyah-b-hiyya» False (¬p) := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) :
    test «hizkiyah-b-hiyya» a True ∧ test «hizkiyah-b-hiyya» a False ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.ErectedEggAmbiguity
