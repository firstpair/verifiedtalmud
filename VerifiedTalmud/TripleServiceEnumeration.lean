import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 7:1:4. Rabbi Zakkai and Rabbi Yohanan give separate and collective counts for three services in one lapse.
MODEL: Repeat the disputed three-service episode in n independent lapses, assuming additive counts and no other acts.
-/
namespace Talmud.TripleServiceEnumeration
open Catalog

def test (v : Person) (n c : Nat) := v=«rabbi-zakkai» ∧ c=3*n ∨ v=«rabbi-yochanan-b-napacha» ∧ c=n

theorem criterion (n x y : Nat) (p : test «rabbi-zakkai» n x) (q : test «rabbi-yochanan-b-napacha» n y) :
    x-y=2*n ∧ (x=y ↔ n=0) := by
  simp [test,«rabbi-zakkai»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n m x : Nat) (p : test «rabbi-zakkai» n x) (q : test «rabbi-yochanan-b-napacha» m x) :
    m=3*n ∧ (n<m ↔ 0<x) := by
  simp [test,«rabbi-zakkai»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TripleServiceEnumeration
