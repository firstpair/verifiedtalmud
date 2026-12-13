import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:6:2. The initial comparison contrasts Rav’s continued exclusion with Rabbi Yohanan’s distinction by intervening parent.
MODEL: Count cases through sons and daughters separately within the stated example before later qualifications.
-/
namespace Talmud.GranddaughterLineDispute
open Catalog

def test (v : Person) (s d n : Nat) := v=«rav» ∧ n=s+d ∨ v=«rabbi-yochanan-b-napacha» ∧ n=s

theorem criterion (s d m n : Nat) (h : test «rav» s d m) (q : test «rabbi-yochanan-b-napacha» s d n) :
    m-n=d ∧ (m=n ↔ d=0) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s d m n : Nat) (h : test «rav» s d m) (q : test «rabbi-yochanan-b-napacha» s d n) :
    m=2*n ↔ s=d := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GranddaughterLineDispute
