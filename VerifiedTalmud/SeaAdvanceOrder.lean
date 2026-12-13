import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:2:4. Eleazar reports Calabria before the Cape of Barbary while the other account places the cape first and Acre and Jaffa second.
MODEL: Represent order only, without geographical or historical inference. Test a single shared occurrence for the cape in both two-event sequences.
-/
namespace Talmud.SeaAdvanceOrder
open Catalog

def test (v : Person) (firstAccount : Prop) (first second cape : Nat) := v=«rabbi-elazar-b-pedat» ∧ first<second ∧ (firstAccount ∧ cape=second ∨ ¬firstAccount ∧ cape=first)

theorem criterion (f s c : Nat) (_h : test «rabbi-elazar-b-pedat» True f s c) :
    ¬test «rabbi-elazar-b-pedat» False f s c := by
  simp [test] at * <;> grind

theorem boundary (f s c a b : Nat) (_h : test «rabbi-elazar-b-pedat» True f s c) (_k : test «rabbi-elazar-b-pedat» False a b c) :
    f<b ∧ s=a := by
  simp [test] at * <;> grind

end Talmud.SeaAdvanceOrder
