import VerifiedTalmud.Catalog
/-! 18b:12–13. The first flag is a match announced by a heavenly voice; the second is another man’s prayer. Even a decreed match can be overtaken through prayer. -/
namespace Talmud.MatchesDecreedAndPrayer
open Catalog

def paragraph12 : List String := ["ומי", "אמר", "שמואל", "שמא", "יקדמנו", "אחר", "והאמר", "רב", "יהודה", "אמר", "שמואל", "בכל", "יום", "ויום", "בת", "קול", "יוצאת", "ואומרת", "בת", "פלוני", "לפלוני", "שדה", "פלוני", "לפלוני"]
def paragraph13 : List String := ["אלא", "שמא", "יקדמנו", "אחר", "ברחמים"]

def words : List String := paragraph12 ++ paragraph13
abbrev threatened (decreed byPrayer : Bool) := !decreed || byPrayer

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 6 = ["בכל", "יום", "ויום", "בת", "קול", "יוצאת"]) ∧
    (threatened true false = false ∧ threatened false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 5 = ["אלא", "שמא", "יקדמנו", "אחר", "ברחמים"]) ∧
    (threatened d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MatchesDecreedAndPrayer
