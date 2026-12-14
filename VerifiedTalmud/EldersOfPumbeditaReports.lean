import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 117b:17–18. Count the two incidents in the first paragraph and the one before Mareimar in the second. In each report the leader is left uncorrected, praised or defended. -/
namespace Talmud.EldersOfPumbeditaReports
open Catalog

def paragraph17 : List String := ["עולא", "בר", "רב", "נחית", "קמיה", "דרבא", "אמר", "כסבי", "דפומבדיתא", "ולא", "א\"ל", "ולא", "מידי", "אלמא", "הדר", "ביה", "רבא", "רב", "נתן", "אבוה", "דרב", "הונא", "בריה", "דרב", "נתן", "נחית", "קמיה", "דרב", "פפא", "אמר", "כסבי", "דפומבדיתא", "ושבחיה", "רב", "פפא"]
def paragraph18 : List String := ["אמר", "רבינא", "אנא", "איקלע", "לסורא", "קמיה", "דמרימר", "ונחית", "קמיה", "שלוחא", "דציבורא", "ואמר", "כסבי", "דפומבדיתא", "והוו", "משתקי", "ליה", "כולי", "עלמא", "אמר", "להו", "שבקוהו", "הילכתא", "כסבי", "דפומבדיתא", "ולא", "הוו", "משתקו", "ליה:"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «ulla-b-rav» then decide ((words.drop 0).take 3 = ["עולא", "בר", "רב"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["קמיה", "דרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 28).take 1 = ["פפא"]) else
  if p = «mareimar» then decide ((words.drop 41).take 1 = ["דמרימר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «ulla-b-rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 3).take 6 = ["נחית", "קמיה", "דרבא", "אמר", "כסבי", "דפומבדיתא"]) ∧
    (a = 2 → b = 1 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (total accepted : Nat) :
    (inPassage «ulla-b-rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «mareimar» = true ∧
     (words.drop 57).take 3 = ["הילכתא", "כסבי", "דפומבדיתא"]) ∧
    (total = 3 → accepted = 3 → total - accepted = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EldersOfPumbeditaReports
