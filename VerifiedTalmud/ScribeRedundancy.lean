import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 36b:12. Rabbi Yehuda assigns two specialized scribes and a third recording both sides.
MODEL: Treat loss of a record as complete and assume surviving copies are accurate. This is a redundancy calculation, not a textual claim about lost records.
-/
namespace Talmud.ScribeRedundancy
open Catalog

def test (v : Person) (left right both : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (left ∨ both) ∧ (right ∨ both)

theorem recovery (l r b : Prop) :
    test «rabbi-yehudah-b-ilai» l r b ↔ b ∨ (l ∧ r) := by
  simp [test] at * <;> grind

theorem failure (l r b : Prop) :
    ¬test «rabbi-yehudah-b-ilai» l r b ↔ ¬b ∧ (¬l ∨ ¬r) := by
  simp [test] at * <;> grind

def load (v : Person) (left right total : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ total=left+right+(left+right)

theorem comparison (l r t : Nat) (h : load «rabbi-yehudah-b-ilai» l r t) :
    t=2*(l+r) ∧ (max l r = t/2 ↔ l=0 ∨ r=0) := by
  unfold load at h
  omega

end Talmud.ScribeRedundancy
