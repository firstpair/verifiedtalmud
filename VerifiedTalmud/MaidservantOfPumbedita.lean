import VerifiedTalmud.Catalog
/-! 38a:17. The first flag selects Ravina’s view; false selects Abaye’s, who is held back by the rule. The second records that freeing her would stop prohibited conduct. The same flags. Ravina is not linked because two sages bear the name. -/
namespace Talmud.MaidservantOfPumbedita
open Catalog

def words : List String := ["ההיא", "אמתא", "דהות", "בפומבדיתא", "דהוו", "קא", "מעבדי", "בה", "אינשי", "איסורא", "אמר", "אביי", "אי", "לאו", "דאמר", "רב", "יהודה", "אמר", "שמואל", "כל", "המשחרר", "עבדו", "עובר", "בעשה", "הוה", "כייפנא", "ליה", "למרה", "וכתיב", "לה", "גיטא", "דחירותא", "רבינא", "אמר", "כי", "הא", "מודה", "רב", "יהודה", "משום", "מילתא", "דאיסורא"]

abbrev masterCompelled (ravinaView stopsProhibitedConduct : Bool) := ravinaView && stopsProhibitedConduct

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 2 = ["אמר", "אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 3 = ["אמר", "שמואל", "כל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["כל", "המשחרר", "עבדו", "עובר", "בעשה"]) ∧
    (masterCompelled false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 8 = ["כי", "הא", "מודה", "רב", "יהודה", "משום", "מילתא", "דאיסורא"]) ∧
    (masterCompelled true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MaidservantOfPumbedita
