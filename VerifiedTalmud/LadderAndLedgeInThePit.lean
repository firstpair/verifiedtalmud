import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:6–7. The first flag marks one of those lowered and not raised; the scraping is done under a pretext, the second flag. Rav Sheshet the ledge, Rabbah and Rav Yosef the stone, Ravina the ladder. -/
namespace Talmud.LadderAndLedgeInThePit
open Catalog

def paragraph6 : List String := ["אמר", "מר", "היו", "מורידין", "אבל", "לא", "מעלין", "השתא", "אחותי", "מחתינן", "אסוקי", "מיבעי", "אמר", "רב", "יוסף", "בר", "חמא", "אמר", "רב", "ששת", "לא", "נצרכא", "שאם", "היתה", "מעלה", "בבור", "מגררה", "דנקיט", "ליה", "עילא", "ואמר", "לא", "תיחות", "חיותא", "עלויה"]
def paragraph7 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "לא", "נצרכא", "שאם", "היתה", "אבן", "על", "פי", "הבאר", "מכסה", "אמר", "לעבורי", "חיותא", "עילויה", "רבינא", "אמר", "שאם", "היה", "סולם", "מסלקו", "אמר", "בעינא", "לאחותי", "ברי", "מאיגרא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayRemoveAid (heretic pretextGiven : Bool) := heretic && pretextGiven

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chama» then decide ((words.drop 13).take 4 = ["רב", "יוסף", "בר", "חמא"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 2 = ["רב", "ששת"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 35).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «ravina-unspecified» then decide ((words.drop 53).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 26).take 4 = ["מגררה", "דנקיט", "ליה", "עילא"]) ∧
    (mayRemoveAid true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (ledge stone ladder : Nat) :
    (inPassage «rav-yosef-b-chama» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 53).take 6 = ["רבינא", "אמר", "שאם", "היה", "סולם", "מסלקו"]) ∧
    (ledge = 1 → stone = 1 → ladder = 1 → ledge + stone + ladder = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LadderAndLedgeInThePit
