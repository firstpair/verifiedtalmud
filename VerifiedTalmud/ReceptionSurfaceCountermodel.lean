import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 5a:3-4. Rabbi Zeira tests whether a stationary recipient establishes that placing needs no four-wide surface.
MODEL: Use the reply’s possibility of an extended garment. Track whether a surface rule is required and whether an adequate surface is in fact supplied at lifting and receipt. The reported outcome is held fixed.
-/
namespace Talmud.ReceptionSurfaceCountermodel
open Catalog

def test (v : Person) (r l a b : Prop) := v=«rav-zera» ∧ ((r → a) ∧ (l → b))

theorem criterion (r l a b : Prop) (q : test «rav-zera» r l a b) (h : ¬a) :
    ¬r ∧ test «rav-zera» False l a b := by
  simp [test] at * <;> grind

theorem boundary (r l : Prop) :
    test «rav-zera» r l True True ∧ test «rav-zera» (¬r) l True True ∧ test «rav-zera» r (¬l) True True := by
  simp [test] at * <;> grind

end Talmud.ReceptionSurfaceCountermodel
