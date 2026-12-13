import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 44a:6-7. Rabbi Yoḥanan limits the shutter dispute to additions.
MODEL: Test whether different rules for additions can explain two different results in a new construction. Ignore other features of the wall.
-/
namespace Talmud.ShutterAnalogy
open Catalog

def test (v : Person) (existing tied hanging : Prop) := existing ∧ (v≠«rabbi-eliezer-b-hyrcanus» ∨ (tied ∧ hanging))

theorem separation (e t h : Prop) :
    e ∧ ¬test «rabbi-eliezer-b-hyrcanus» e t h ↔ e ∧ (¬t ∨ ¬h) := by
  simp [test] at * <;> grind

theorem repair (e t h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» e True h ∧ test «rabbi-eliezer-b-hyrcanus» e t True ↔ test «rabbi-eliezer-b-hyrcanus» e t h := by
  simp [test] at * <;> grind

end Talmud.ShutterAnalogy
