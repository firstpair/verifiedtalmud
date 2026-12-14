import VerifiedTalmud.Catalog
/-! 52a:8. Test only whether each proposed reason is present. The three explanations cite travel, high value and temperament. They need not be exclusive rulings. Require the value rationale to apply and both alternative rationales to be absent. -/
namespace Talmud.HeiferThreeExplanations
open Catalog

def words : List String := ["אמר", "אביי", "במוליכה", "מעיר", "לעיר", "רבא", "אמר", "שאני", "פרה", "דדמיה", "יקרין", "רבינא", "אמר", "במורד':"]

abbrev reason (speaker : Person) (travel costly unruly : Bool) := if speaker = «abaye» then travel else if speaker = «rava» then costly else unruly

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 11).take 1 = ["רבינא"]) else
  false

theorem textualCase (t c u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "במוליכה", "מעיר", "לעיר"] ∧
     (words.drop 5).take 6 = ["רבא", "אמר", "שאני", "פרה", "דדמיה", "יקרין"] ∧
     (words.drop 11).take 3 = ["רבינא", "אמר", "במורד':"]) ∧
    ((reason «abaye» t c u ≠ reason «rava» t c u ∧ reason «abaye» t c u ≠ reason «ravina-(i)» t c u) ↔ c = u ∧ t ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> cases u <;> decide

theorem consequence (t c u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 7).take 4 = ["שאני", "פרה", "דדמיה", "יקרין"]) ∧
    ((reason «rava» t c u = true ∧ reason «abaye» t c u = false ∧ reason «ravina-(i)» t c u = false) ↔ t = false ∧ c = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> cases u <;> decide

end Talmud.HeiferThreeExplanations
