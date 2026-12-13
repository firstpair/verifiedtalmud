import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 23a:11. Rav’s annual figure challenges a one-cow inference about Rabbi Elazar ben Azarya while the reply attributes the neighbor’s animal to him by nonprotest.
MODEL: Use 13000 calves counted for tithing as a lower bound on annual herd participation, not 13000 separate tithe payments. Keep the neighbor’s cow outside the count.
-/
namespace Talmud.NeighborCowAttribution
open Catalog

def test (v w : Person) (n y : Nat) := v=«rav» ∧ w=«rabbi-elazar-b-azaryah» ∧ (13000≤n ∧ y=n+1)

theorem criterion (n y : Nat) (q : test «rav» «rabbi-elazar-b-azaryah» n y) :
    13001≤y ∧ 1<n := by
  simp [test,«rav»,«rabbi-elazar-b-azaryah»] at * <;> omega

theorem boundary (n y a b : Nat) (q : test «rav» «rabbi-elazar-b-azaryah» n y) (h : test «rav» «rabbi-elazar-b-azaryah» a b) :
    (y=b ↔ n=a) ∧ y-b=n-a := by
  simp [test,«rav»,«rabbi-elazar-b-azaryah»] at * <;> omega

end Talmud.NeighborCowAttribution
