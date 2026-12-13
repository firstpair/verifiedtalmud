import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:5. Rabbi Zeira allows an effect within the day as against an end-only account.
MODEL: Fix the no-goat case explicit in Hebrew but omitted in English. Use elapsed units up to the close.
-/
namespace Talmud.AtonementBeforeClose
open Catalog

def test (v : Person) (e t : Nat) := v=«rav-zera» ∧ (0<t ∧ t≤e)

theorem criterion (e t : Nat) :
    test «rav-zera» e t ∧ t≠e ↔ 0<t ∧ t<e := by
  simp [test] at * <;> grind

theorem boundary (e : Nat) :
    test «rav-zera» e 1 ∧ 1≠e ↔ 2≤e := by
  simp [test] at * <;> grind

end Talmud.AtonementBeforeClose
