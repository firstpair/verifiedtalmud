import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 19a:7-17. Rabbi Yehoshua ben Levi counts twenty-four while Rabbi Elazar finds three. The Gemara distinguishes analogical extension from direct enumeration.
MODEL: Assume direct cases are a subset, count each extension once and treat applications outside the Mishnah as excluded.
-/
namespace Talmud.AnalogicalInventory
open Catalog

def test (v : Person) (direct inferred : Nat) := direct+(if v=«rabbi-yehoshua-b-levi» then inferred else 0)

theorem difference (d i : Nat) :
    (test «rabbi-yehoshua-b-levi» d i=24 ∧ test «rabbi-elazar-b-pedat» d i=3) ↔ d=3 ∧ i=21 := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-elazar-b-pedat»] at * <;> omega

theorem commonIncrease (d i k : Nat) (a : test «rabbi-yehoshua-b-levi» d i=24) (b : test «rabbi-elazar-b-pedat» d i=3) :
    test «rabbi-yehoshua-b-levi» (d+k) i=test «rabbi-elazar-b-pedat» (d+k) i+21 ∧ test «rabbi-yehoshua-b-levi» (d+k) i≤8*test «rabbi-elazar-b-pedat» (d+k) i := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-elazar-b-pedat»] at * <;> omega

end Talmud.AnalogicalInventory
