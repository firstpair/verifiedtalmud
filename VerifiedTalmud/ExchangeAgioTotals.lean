import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 1:4:7. Rabbi Elazar attributes the double charge to Rabbi Meir. The report in Rav’s name explicitly totals three with the Torah component.
MODEL: Compare independent transactions meeting the stated condition, each tendering a sela and taking change. Count charges only.
-/
namespace Talmud.ExchangeAgioTotals
open Catalog

def test (v : Person) (transactions fees : Nat) := v=«rabbi-elazar-b-pedat» ∧ fees=transactions+transactions ∨ v=«rav» ∧ fees=transactions+transactions+transactions

theorem criterion (n a b : Nat) (h : test «rabbi-elazar-b-pedat» n a) (k : test «rav» n b) :
    b-a=n ∧ 2*b=3*a := by
  simp [test,«rabbi-elazar-b-pedat»,«rav»] at * <;> grind

theorem boundary (n a b p : Nat) (h : test «rabbi-elazar-b-pedat» n a) (k : test «rav» n b) :
    (a≤p ∧ p<b) ↔ 2*n≤p ∧ p<3*n := by
  simp [test,«rabbi-elazar-b-pedat»,«rav»] at * <;> grind

end Talmud.ExchangeAgioTotals
