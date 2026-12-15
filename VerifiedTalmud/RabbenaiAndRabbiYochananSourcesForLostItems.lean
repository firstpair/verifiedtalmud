import VerifiedTalmud.Catalog
/-! 27a:17–18. The flags mark that the lost item actually came into the finder’s hand and that it was lost to everyone (for example swept away by a river). Rabbenai’s rule, derived here from “and you have found it”, makes the item a found item only once it comes into his hand. Rabbi Yoḥanan’s rule, derived from “from him”, frees the finder from returning an item that is lost to him and to everyone. The flags are those of the first theorem. -/
namespace Talmud.RabbenaiAndRabbiYochananSourcesForLostItems
open Catalog

def paragraph17 : List String := ["ואידך", "הא", "דרבנאי", "מנא", "ליה", "נפקא", "ליה", "מומצאתה"]
def paragraph18 : List String := ["ואידך", "הא", "דרבי", "יוחנן", "מנא", "ליה", "נפקא", "ליה", "ממנו", "ואידך", "ממנו", "לא", "משמע", "ליה"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustReturn (cameToHand lostToAll : Bool) : Bool := cameToHand && !lostToAll

def inPassage (p : Person) : Bool :=
  if p = «ravnai» then decide ((words.drop 2).take 1 = ["דרבנאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ravnai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["ואידך", "הא", "דרבנאי", "מנא", "ליה", "נפקא", "ליה", "מומצאתה"]) ∧
    (mustReturn false l = false ∧ mustReturn true false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravnai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 9 = ["ואידך", "הא", "דרבי", "יוחנן", "מנא", "ליה", "נפקא", "ליה", "ממנו"]) ∧
    (mustReturn c true = false ∧ mustReturn true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RabbenaiAndRabbiYochananSourcesForLostItems
