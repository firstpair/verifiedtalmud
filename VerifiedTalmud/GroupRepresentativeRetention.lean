import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 99a:4. Rav Ashi reads five groups of five as retaining an original member.
MODEL: Extend the stated arrangement to g positive groups, sending one member to each of the other groups and requiring at least one original member to stay.
-/
namespace Talmud.GroupRepresentativeRetention
open Catalog

def test (v : Person) (g n : Nat) := v=«rav-ashi» ∧ (0<g ∧ 1≤n-(g-1))

theorem criterion (g n : Nat) (p : 0<g) :
    test «rav-ashi» g n ↔ g≤n := by
  simp [test] at * <;> grind

theorem boundary (g n k : Nat) (h : test «rav-ashi» g n) :
    test «rav-ashi» (g+k) n ↔ k≤n-g := by
  simp [test] at * <;> grind

end Talmud.GroupRepresentativeRetention
