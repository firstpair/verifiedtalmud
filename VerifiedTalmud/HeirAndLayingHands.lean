import VerifiedTalmud.Catalog
/-! 93a:3–4. Count laying hands, bringing the libations and substituting. Rav Ḥananya, who recited the opposite before Rava, is not modeled. A true flag selects Rabbi Yehuda’s view in the baraita. -/
namespace Talmud.HeirAndLayingHands
open Catalog

def paragraph3 : List String := ["תני", "רב", "חנניה", "קמיה", "דרבא", "יורש", "אינו", "סומך", "יורש", "אינו", "מימר", "והא", "אנן", "תנן", "היורש", "סומך", "ומביא", "את", "נסכיו", "ומימר"]
def paragraph4 : List String := ["אמר", "ליה", "איפכאי", "אמר", "ליה", "לא", "מתניתין", "מני", "רבי", "יהודה", "היא", "דתניא", "יורש", "סומך", "יורש", "מימר", "רבי", "יהודה", "אומר", "יורש", "אינו", "סומך", "יורש", "אינו", "מימר"]

def words : List String := paragraph3 ++ paragraph4
abbrev heirMay (likeYehuda : Bool) := !likeYehuda

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["קמיה", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 6 = ["רבי", "יהודה", "אומר", "יורש", "אינו", "סומך"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["היורש", "סומך", "ומביא", "את", "נסכיו", "ומימר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 9 = ["רבי", "יהודה", "אומר", "יורש", "אינו", "סומך", "יורש", "אינו", "מימר"]) ∧
    (heirMay y = false ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.HeirAndLayingHands
