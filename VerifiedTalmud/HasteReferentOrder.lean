import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 9a:25-28. Rabbi Abba distinguishes evening redemption from daytime departure and locates the dispute in whose haste supplies the endpoint.
MODEL: Compare Egyptian haste at e and Israelite haste at i as ordered markers for the two readings, following the translation. Test time t strictly before each marker.
-/
namespace Talmud.HasteReferentOrder
open Catalog

def test (v : Person) (e i t : Nat) := e<i ∧ (v=«rabbi-elazar-b-azaryah» ∧ t<e ∨ v=«rabbi-akiva» ∧ t<i)

theorem criterion (e i t : Nat) :
    test «rabbi-akiva» e i t ∧ ¬test «rabbi-elazar-b-azaryah» e i t ↔ e≤t ∧ t<i := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-akiva»] at * <;> grind

theorem boundary (e i t k : Nat) (q : test «rabbi-elazar-b-azaryah» e i t) :
    test «rabbi-akiva» e i (t+k) ∧ ¬test «rabbi-elazar-b-azaryah» e i (t+k) ↔ e-t≤k ∧ k<i-t := by
  simp [test,«rabbi-elazar-b-azaryah»,«rabbi-akiva»] at * <;> grind

end Talmud.HasteReferentOrder
