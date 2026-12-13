import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 15:3:5. Rabbi Yirmeya and Rabbi Zeira transmit the distributed rinsing example after the later-hours cup exception.
MODEL: Count cups c and other dishes d in the example’s setting, with l marking after the afternoon cutoff. Model the maximum eligible wash count x for this timing rule only.
-/
namespace Talmud.RinsingCupException
open Catalog

def test (v w : Person) (l : Prop) (c d x : Nat) := v=«rabbi-yirmeyah» ∧ w=«rav-zera» ∧ ((l → x=c) ∧ (¬l → x=c+d))

theorem criterion (c d x z : Nat) (h : test «rabbi-yirmeyah» «rav-zera» True c d x) (k : test «rabbi-yirmeyah» «rav-zera» False c d z) :
    x≤z ∧ z-x=d := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

theorem boundary (c d x : Nat) :
    test «rabbi-yirmeyah» «rav-zera» False c d x ∧ test «rabbi-yirmeyah» «rav-zera» True c d x ↔ d=0 ∧ x=c := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

end Talmud.RinsingCupException
