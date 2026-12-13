import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 77b:7-9. Rabbi Elazar reads Rabbi Eliezer as requiring pairs. Rabbi Yirmeya bar Taḥlifa answers that one remaining unit can mean one pair.
MODEL: Start after the first qualifying presentation. Count remaining individual heads and complete pairs only.
-/
namespace Talmud.PairRemainder
open Catalog

def test (v : Person) (heads pairs rest : Nat) := v=«rabbi-elazar-b-pedat» ∧ heads=2*pairs+rest

theorem objection (n a b : Nat) (h : test «rabbi-elazar-b-pedat» n a 1) :
    ¬test «rabbi-elazar-b-pedat» n b 0 := by
  simp [test] at * <;> omega

theorem answer (n a : Nat) :
    test «rabbi-elazar-b-pedat» n a 2 ↔ test «rabbi-elazar-b-pedat» n (a+1) 0 := by
  simp [test] at * <;> omega

end Talmud.PairRemainder
