import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:4:8. Rabbi Elazar son of Rabbi Yose distinguishes assurance about drawn water from assurance of forty seah.
MODEL: Let b mean acceptable source and n the volume in whole seah. Compare the cited any-positive-amount reasoning with the forty-seah check. The flag selects the independent measurement test.
-/
namespace Talmud.BathSourceAndVolume
open Catalog

def test (v : Person) (b m : Prop) (n : Nat) := v=«rabbi-elazar-b-yose» ∧ (b ∧ 0<n ∧ (m → 40≤n))

theorem criterion (b : Prop) (n : Nat) :
    test «rabbi-elazar-b-yose» b False n ∧ ¬test «rabbi-elazar-b-yose» b True n ↔ b ∧ 0<n ∧ n<40 := by
  simp [test] at * <;> grind

theorem boundary (b n : Prop) (x y : Nat) (q : test «rabbi-elazar-b-yose» b False x) (p : ¬test «rabbi-elazar-b-yose» b True x) :
    test «rabbi-elazar-b-yose» n True (x+y) ↔ b ∧ n ∧ 0<x ∧ 0<40-x ∧ 40-x≤y := by
  by_cases h : n <;> by_cases k : b <;> simp [test,h,k] at * <;> omega

end Talmud.BathSourceAndVolume
