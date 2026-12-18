import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:7. Rabbi Abbahu likens eating bread without drying the hands to eating impure bread.
MODEL: Test only the scope of the one-way comparison after washing. Mark eating bread b, drying d and application of the comparison i. Do not infer actual impurity or its converse.
-/
namespace Talmud.BreadDryingImplication
open Catalog

def test (v : Person) (b d i : Prop) := v=«rabbi-abahu» ∧ ((b ∧ ¬d → i))

def attribution7 : List String := ["אמר", "רבי", "אבהו", "כל", "האוכל", "פת", "בלא", "ניגוב", "ידים", "כאילו", "אוכל", "לחם", "טמא", "שנאמר", "(יחזקאל", "ד,", "יג)", "ויאמר", "ה'", "ככה", "יאכלו", "בני", "ישראל", "את", "לחמם", "טמא", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((attribution7.drop 14).take 3 = ["(יחזקאל", "ד,", "יג)"]) else
  false

theorem criterion (b d : Prop) :
    (participant «ezekiel» = true) ∧
    (¬test «rabbi-abahu» b d False ↔ b ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (b i : Prop) (q : b) :
    (participant «ezekiel» = true) ∧
    (test «rabbi-abahu» b True i ∧ (test «rabbi-abahu» b False i ↔ i)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BreadDryingImplication
