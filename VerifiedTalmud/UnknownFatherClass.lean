import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 1:9:4. Rabbi Yohanan’s reported reply to Rabbi Eleazar shows how individual uncertainty can coexist with a uniformly priestly candidate group.
MODEL: Use the passage’s simplified group case. Let n count eligible candidates and c those known to be priests. Require 0<n and c≤n. Unknown identity u means multiple remaining candidates. p records certainty of the group property only, not personal eligibility.
-/
namespace Talmud.UnknownFatherClass
open Catalog

def test (v w : Person) (u p : Prop) (n c : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ c≤n ∧ (u ↔ 1<n) ∧ (p ↔ c=n))

theorem criterion (n c : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» True True n c ↔ 2≤c ∧ n=c := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (u p : Prop) (n c : Nat) (q : test «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» u p n c) (k : 0<c) (h : ¬p) :
    u ∧ 0<n-c := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.UnknownFatherClass
