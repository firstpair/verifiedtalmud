import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 45b:2-3. Rav Naḥman distinguishes authorship from mere possession and transmits two traditions for a scroll found with a gentile.
MODEL: Restrict to this holder. Test permission to read, keeping purchase for storage separate.
-/
namespace Talmud.ScrollProvenance
open Catalog

def test (v : Person) (knownWriter lenient : Prop) := v=«rav-nachman-b-yaakov» ∧ ¬knownWriter ∧ lenient

theorem distinct (w : Prop) :
    ¬(test «rav-nachman-b-yaakov» w True ↔ test «rav-nachman-b-yaakov» w False) ↔ ¬w := by
  simp [test] at * <;> grind

theorem purchase :
    ¬∃ f : Prop → Prop, ∀ l : Prop, test «rav-nachman-b-yaakov» False l ↔ f True := by
  rintro ⟨f,h⟩; have x:=h True; have y:=h False; simp [test] at x y; exact y x

end Talmud.ScrollProvenance
