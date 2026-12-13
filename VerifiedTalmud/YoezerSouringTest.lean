import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:6:1. Yoezer reports the Elder Gamliel’s independent leavening threshold. Rabbi Eliezer follows the final addition.
MODEL: Use additive leavening strengths and hold combined sufficiency fixed. The local English mistakenly begins with spices. The Hebrew describes leaven.
-/
namespace Talmud.YoezerSouringTest
open Catalog

def test (v : Person) (ordinary sacred needed : Nat) (lastSacred : Prop) := (v=«yoezer-master-of-the-temple» ∧ needed≤sacred) ∨ (v=«rabbi-eliezer-b-hyrcanus» ∧ lastSacred ∧ needed≤ordinary+sacred)

theorem criterion (o s n : Nat) (l : Prop) (_h : o<n) (_k : s<n) :
    (test «rabbi-eliezer-b-hyrcanus» o s n l ∧ ¬test «yoezer-master-of-the-temple» o s n l) ↔ l ∧ n-s≤o := by
  simp [test,«yoezer-master-of-the-temple»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (o s n : Nat) (_h : o<n) (_k : s<n) :
    (∃ l : Prop, test «rabbi-eliezer-b-hyrcanus» o s n l ∧ ¬test «yoezer-master-of-the-temple» o s n l) ↔ n≤o+s := by
  constructor
  · rintro ⟨l,t⟩
    simp [test,«yoezer-master-of-the-temple»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind
  · intro x
    exact ⟨True,by simp [test,«yoezer-master-of-the-temple»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind⟩

end Talmud.YoezerSouringTest
