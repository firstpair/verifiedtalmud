import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 139b:11. Rabbi Yehuda names vessels by day while Rabbi Tzadok refers to the guests.
MODEL: Compare fixed vessel capacity and guest need as two hypothetical maximum quantities, leaving absolute volumes unspecified.
-/
namespace Talmud.AnumlinGuestMeasure
open Catalog

def test (v : Person) (f : Prop) (c g n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (((f ∧ n≤c) ∨ (¬f ∧ n≤g)))

theorem criterion (c g n : Nat) :
    test «rabbi-yehudah-b-ilai» True c g n ∧ ¬test «rabbi-yehudah-b-ilai» False c g n ↔ g<n ∧ n≤c := by
  simp [test] at * <;> grind

theorem boundary (c g n : Nat) :
    test «rabbi-yehudah-b-ilai» True c g n ∧ test «rabbi-yehudah-b-ilai» False c g n ↔ n≤min c g := by
  simp [test] at * <;> grind

end Talmud.AnumlinGuestMeasure
