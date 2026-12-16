import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 118b:1. Rabbi Avdimi bar Ḥasa introduces this verse at the end of 118a. The exposition connects Taanath with lamenting. The model tracks a visible location after the sanctuary is gone. Use visibility as the former local criterion for eating offerings of lesser sanctity. While the sanctuary stands there is no loss. Afterward the lost privilege concerns exactly the formerly eligible locations. -/
namespace Talmud.TheLamentAtTaanathShiloh
open Catalog

def words : List String := ["ולו", "תאנת", "שילה", "מקום", "שכל", "הרואה", "אותו", "מתאנח", "עליו", "על", "אכילת", "קדשים", "שלו"]

abbrev lost987 (visible stood : Bool) := visible && !stood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avdimi-b-hasa» then decide ((words.drop 0).take 3 = ["ולו", "תאנת", "שילה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-avdimi-b-hasa» = true ∧
     (words.drop 0).take 9 = ["ולו", "תאנת", "שילה", "מקום", "שכל", "הרואה", "אותו", "מתאנח", "עליו"]) ∧
    (lost987 v false = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-avdimi-b-hasa» = true ∧
     (words.drop 9).take 4 = ["על", "אכילת", "קדשים", "שלו"]) ∧
    (lost987 v true ≠ lost987 v false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheLamentAtTaanathShiloh
