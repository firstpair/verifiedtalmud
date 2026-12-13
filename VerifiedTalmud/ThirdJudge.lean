import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 23a:1-12. Rabbi Meir gives the joint choice to the litigants, the Sages to their chosen judges. The Gemara rejects selecting whole courts.
MODEL: Fix the first two appointments and a distinct eligible third candidate. Compare unanimous selection by each proposed pair.
-/
namespace Talmud.ThirdJudge
open Catalog

def test (v : Person) (partyA partyB : Prop) := v=«rabbi-meir» ∧ partyA ∧ partyB
def sages (judgeA judgeB : Prop) := judgeA ∧ judgeB

theorem asymmetry (p q a b : Prop) :
    (test «rabbi-meir» p q ∧ ¬sages a b) ↔ p ∧ q ∧ (¬a ∨ ¬b) := by
  simp [test,sages] at * <;> grind

theorem delegation (p q a b : Prop) (h : p → a) (k : q → b) :
    (test «rabbi-meir» p q → sages a b) ∧ ((sages a b ∧ ¬test «rabbi-meir» p q) ↔ a ∧ b ∧ (¬p ∨ ¬q)) := by
  simp [test,sages] at * <;> grind

end Talmud.ThirdJudge
