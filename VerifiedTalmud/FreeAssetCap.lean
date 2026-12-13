import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 128b:7-10. Rabbi Abba restricts half recovery to unencumbered assets despite the testimony. Mar bar Rav Ashi challenges the oath analysis.
MODEL: Assume completion of the stated oath process and collection up to available value. Half-debt is an integral input. No assumption about independent enforcement.
-/
namespace Talmud.FreeAssetCap
open Catalog

def collect (v : Person) (half free pledged : Nat) :=
  min half (if v=«rabbi-abba» then free else free+pledged)

theorem unreachable (h f p : Nat) (k : h≤f+p) :
    h-collect «rabbi-abba» h f p = h-f ∧ h-collect «rabbi-abba» h f p≤p := by
  simp [collect]; omega

theorem release (h f p x : Nat) (_k : x≤p) :
    collect «rabbi-abba» h (f+x) (p-x)-collect «rabbi-abba» h f p=min x (h-f) := by
  simp [collect]; omega

end Talmud.FreeAssetCap
