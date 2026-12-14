import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88a:5–7. The baraita frees the owner and the laborer. A buyer is neither. The flags mark a fig tree standing in a garden and its branch leaning into a courtyard, where the fruit is already fixed for tithe. -/
namespace Talmud.LaborerEatsBuyerTithes
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "חנינא", "חוזאה", "כנפשך", "כך", "נפשו", "של", "פועל", "מה", "נפשך", "אוכל", "ופטור", "אף", "נפשו", "של", "פועל", "אוכל", "ופטור"]
def paragraph6 : List String := ["הא", "לוקח", "חייב", "מאי", "לאו", "בשדה"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "הכא", "בתאנה", "העומדת", "בגינה", "ונופה", "נוטה", "לחצר", "עסקינן", "ולמאן", "דאמר", "לבית", "לבית"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev eatsUntithed (owner laborer : Bool) := owner || laborer
abbrev fixedForTithe (treeInGarden branchInCourtyard : Bool) := treeInGarden && branchInCourtyard

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-of-hozaa» then decide ((words.drop 2).take 2 = ["חנינא", "חוזאה"]) else
  if p = «rav-pappa» then decide ((words.drop 25).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (o l : Bool) :
    (inPassage «rav-hanina-of-hozaa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 19).take 3 = ["הא", "לוקח", "חייב"]) ∧
    (eatsUntithed o l = false ↔ o = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (g c : Bool) :
    (inPassage «rav-hanina-of-hozaa» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 6 = ["בתאנה", "העומדת", "בגינה", "ונופה", "נוטה", "לחצר"]) ∧
    (fixedForTithe g c = true ↔ g = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.LaborerEatsBuyerTithes
