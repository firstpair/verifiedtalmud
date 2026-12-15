import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:11. Rava asks Rabba bar Mari about a proverb. The cited verse depicts a sated soul rejecting even honey. The model covers only the two examples in the verse. The hungry soul welcomes even the bitter example that contrasts with honey. -/
namespace Talmud.HungerAndTheBitterTaste
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "כלבא", "בכפניה", "גללי", "מבלע", "דכתיב", "(משלי", "כז,", "ז)", "נפש", "שבעה", "תבוס", "נופת", "ונפש", "רעבה", "כל", "מר", "מתוק"]

abbrev welcomes (hungry bitter : Bool) := if hungry then some true else if bitter then none else some false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 19).take 4 = ["נפש", "שבעה", "תבוס", "נופת"]) ∧
    (welcomes false false = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 23).take 5 = ["ונפש", "רעבה", "כל", "מר", "מתוק"]) ∧
    (welcomes true true = some true ∧ welcomes true true ≠ welcomes false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HungerAndTheBitterTaste
