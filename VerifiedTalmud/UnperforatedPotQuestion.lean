import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 70a:6–8. The flags mark a hole at planting and a hole made afterwards. Abaye suggests the second reading. Count sowings in each case as the reply does. -/
namespace Talmud.UnperforatedPotQuestion
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "ר'", "חנינא", "בר", "מניומי", "לאביי", "עציץ", "שאינו", "נקוב", "מהו", "אי", "לא", "נקוב", "הא", "לא", "נקוב"]
def paragraph7 : List String := ["דלמא", "חזר", "ונקבו", "קא", "אמרת"]
def paragraph8 : List String := ["הכא", "חדא", "זריעה", "היא", "איחבורי", "הוא", "דקא", "מיחברא", "ועולה", "התם", "שתי", "זריעות", "נינהו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev question (holedNow holedLater : Bool) := !holedNow && holedLater

def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-b-minyomi» then decide ((words.drop 3).take 3 = ["חנינא", "בר", "מניומי"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["לאביי"]) else
  false

theorem textualCase (n l : Bool) :
    (inPassage «rav-hanina-b-minyomi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["עציץ", "שאינו", "נקוב", "מהו"] ∧
     (words.drop 17).take 5 = ["דלמא", "חזר", "ונקבו", "קא", "אמרת"]) ∧
    (question n l = true ↔ n = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-hanina-b-minyomi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 3 = ["חדא", "זריעה", "היא"] ∧
     (words.drop 32).take 3 = ["שתי", "זריעות", "נינהו"]) ∧
    (a = 1 → b = 2 → a < b ∧ b - a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UnperforatedPotQuestion
