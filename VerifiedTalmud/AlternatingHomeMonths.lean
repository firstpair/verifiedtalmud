import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62a:1-2. Rav allows a month away alternating with a month home and Rabbi Yohanan compares a month away with two months home.
MODEL: Use complete rotations only and compare totals over identical spans. These are proposed customary patterns rather than mandatory schedules.
-/
namespace Talmud.AlternatingHomeMonths
open Catalog

def test (v : Person) (a h : Nat) := v=«rav» ∧ a=h ∨ v=«rabbi-yochanan-b-napacha» ∧ h=2*a

theorem criterion (a h b k : Nat) (u : test «rav» a h) (q : test «rabbi-yochanan-b-napacha» b k) (t : a+h=b+k) :
    2*a=3*b ∧ k-h=a-b := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a h b k : Nat) (u : test «rav» a h) (q : test «rabbi-yochanan-b-napacha» b k) (t : a+h=b+k) :
    (a+h)%6=0 ∧ (a+h=12 → a=6 ∧ b=4) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.AlternatingHomeMonths
