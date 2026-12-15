import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67a:14. The value is whether he forbids the alley (none: open question). A private exit to a valley is settled: it is his main entrance and he does not forbid the alley. An exit to an enclosure is the open question here; the answer lies on the next page. Rav Naḥman bar Ami answers from a tradition received from his teachers (mishmei de’ulpana). -/
namespace Talmud.GentileCourtyardOpenToAnEnclosure
open Catalog

def words : List String := ["איבעיא", "להו", "פתוח", "לקרפף", "מהו", "א\"ר", "נחמן", "בר", "אמי", "משמיה", "דאולפנא"]

abbrev settledFor (toValley toEnclosure : Bool) : Option Bool := if toValley then some false else if toEnclosure then none else some true
abbrev answersFromTradition (p : Person) : Bool := decide (p = «rav-nahman-b-ami»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-ami» then decide ((words.drop 6).take 3 = ["נחמן", "בר", "אמי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nahman-b-ami» = true ∧
     (words.drop 0).take 5 = ["איבעיא", "להו", "פתוח", "לקרפף", "מהו"]) ∧
    (settledFor true e = some false ∧ settledFor false true = none ∧ settledFor false false = some true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-ami» = true ∧
     (words.drop 5).take 6 = ["א\"ר", "נחמן", "בר", "אמי", "משמיה", "דאולפנא"]) ∧
    (answersFromTradition «rav-nahman-b-ami» = true ∧ ∀ p : Person, answersFromTradition p = true → p = «rav-nahman-b-ami») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.GentileCourtyardOpenToAnEnclosure
