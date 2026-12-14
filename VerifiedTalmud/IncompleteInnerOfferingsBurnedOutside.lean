import VerifiedTalmud.Catalog
/-! 107a:12. The flags record that the item is burned inside, that it became incomplete, and Rabbi Akiva’s view. Rabbi Akiva holds him liable. A complete offering burned inside brings liability outside on either view. -/
namespace Talmud.IncompleteInnerOfferingsBurnedOutside
open Catalog

def words : List String := ["ורבי", "עקיבא", "מוקטרי", "פנים", "שחסרו", "והעלו", "בחוץ", "חייב"]

abbrev liableOutside (burnedInside incomplete akivaView : Bool) := burnedInside && (akivaView || !incomplete)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ורבי", "עקיבא", "מוקטרי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 6 = ["מוקטרי", "פנים", "שחסרו", "והעלו", "בחוץ", "חייב"]) ∧
    (liableOutside true true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ורבי", "עקיבא", "מוקטרי", "פנים"]) ∧
    (liableOutside true false false = true ∧ liableOutside false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncompleteInnerOfferingsBurnedOutside
