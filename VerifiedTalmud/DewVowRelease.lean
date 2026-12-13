import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:1:5. Tanḥum of Edrei reports the proposed release of the entire vow through partial release.
MODEL: Assume dew and rain were both included and compare independent release with the joint reading. The alternate narrative remains distinct.
-/
namespace Talmud.DewVowRelease
open Catalog

def test (v : Person) (rain dew freeDew : Prop) := v=«rebbi-tanhum-from-edrei» ∧ (freeDew ↔ rain ∨ dew)

theorem criterion (r d f : Prop) (h : test «rebbi-tanhum-from-edrei» r d f) :
    (f ∧ ¬d) ↔ r ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (r d : Prop) :
    test «rebbi-tanhum-from-edrei» r d True ∧ test «rebbi-tanhum-from-edrei» d r True ↔ r ∨ d := by
  simp [test] at * <;> grind

end Talmud.DewVowRelease
