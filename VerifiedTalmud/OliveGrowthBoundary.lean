import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 43a:2-3. Rav Yirmeya bar Abba and Rabbi Yehuda describe olive oil under different names by the same growth bound.
MODEL: Model only the common description using exact thirds. Scale growth to a positive total of any size, without identifying other named substances.
-/
namespace Talmud.OliveGrowthBoundary
open Catalog

def test (v w : Person) (x n : Nat) := v=«rav-yirmeyah-b-abba» ∧ w=«rabbi-yehudah-b-ilai» ∧ (0<n ∧ 3*x<n)

theorem criterion (x n : Nat) :
    test «rav-yirmeyah-b-abba» «rabbi-yehudah-b-ilai» x n ∧ ¬test «rav-yirmeyah-b-abba» «rabbi-yehudah-b-ilai» (x+1) n ↔ 1≤n-3*x ∧ n-3*x≤3 := by
  simp [test,«rav-yirmeyah-b-abba»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (x n y : Nat) :
    test «rav-yirmeyah-b-abba» «rabbi-yehudah-b-ilai» x n → test «rav-yirmeyah-b-abba» «rabbi-yehudah-b-ilai» y n → test «rav-yirmeyah-b-abba» «rabbi-yehudah-b-ilai» (x+y) (n+n) := by
  simp [test,«rav-yirmeyah-b-abba»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OliveGrowthBoundary
