import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 16a:4-8. The attribution of Middot to Rabbi Eliezer ben Yaakov is tested by a twenty-cubit opening and the additional platform.
MODEL: Use half-cubits and the conventional earlier Temple witness identification. Compare vertical heights only, without reconstructing perspective.
-/
namespace Talmud.EasternElevation
open Catalog

def test (v : Person) (added gate : Nat) := v=«rabbi-eliezer-b-yaakov-(i)» ∧ gate≤12+15+12+added

theorem window (g : Nat) :
    test «rabbi-eliezer-b-yaakov-(i)» 5 g ∧ ¬test «rabbi-eliezer-b-yaakov-(i)» 0 g ↔ 40≤g ∧ g≤44 := by
  simp [test] at * <;> omega

theorem margin (k : Nat) :
    test «rabbi-eliezer-b-yaakov-(i)» 5 (40+k) ↔ k≤4 := by
  simp [test] at * <;> omega

end Talmud.EasternElevation
