import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:3:17. Rabbi Shimon ben Halafta recounts the mistaken inference from honey at the surface to the contents of the barrel.
MODEL: Assume figs below a honey layer and an otherwise reachable interior. Model depths in whole units without guessing the actual dimensions.
-/
namespace Talmud.BarrelSurfaceInference
open Catalog

def test (v : Person) (h x y : Nat) := v=«shimon-b-chalafta» ∧ (x<h ∧ h≤y)

theorem criterion (h x y : Nat) (q : test «shimon-b-chalafta» h x y) :
    x<y ∧ y-x=(h-x)+(y-h) := by
  simp [test] at * <;> grind

theorem boundary (h x y : Nat) (q : test «shimon-b-chalafta» h x y) :
    test «shimon-b-chalafta» (h+1) x y ↔ h<y := by
  simp [test] at * <;> grind

end Talmud.BarrelSurfaceInference
