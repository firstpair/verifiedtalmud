import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 131b:2. Rabbi Eliezer’s extension to preparations cannot rely solely on the omer and two loaves because they serve a sacred need.
MODEL: Compare the proposed analogy with the independent textual reading. A shared sacred need is required for that analogy here.
-/
namespace Talmud.LulavDerivation
open Catalog

def test (v : Person) (shared text : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (shared ∨ text)

theorem textOnly (s t : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» s t ∧ ¬s) ↔ ¬s ∧ t := by
  simp [test] at * <;> grind

theorem robust (s t : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» False t ∧ test «rabbi-eliezer-b-hyrcanus» s False) ↔ s ∧ t := by
  simp [test] at * <;> grind

end Talmud.LulavDerivation
