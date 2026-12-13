import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:9:9. Rabbi Eliezer pictures a person standing at the Ophel and reaching the Kidron water as the threshold in the question about rain.
MODEL: Use a vertical model with height h of the standing point, reach r and water level l. Test the image of reachable water rather than proposing a geographic measurement or a contemporary instruction.
-/
namespace Talmud.OphelWaterThreshold
open Catalog

def test (v : Person) (h r l : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (h≤l+r)

theorem criterion (h r l k : Nat) :
    test «rabbi-eliezer-b-hyrcanus» h r (l+k) ↔ h-(l+r)≤k := by
  simp [test] at * <;> grind

theorem boundary (h r l k : Nat) (q : k≤l) :
    test «rabbi-eliezer-b-hyrcanus» h (r+k) (l-k) ↔ test «rabbi-eliezer-b-hyrcanus» h r l := by
  simp [test] at * <;> grind

end Talmud.OphelWaterThreshold
