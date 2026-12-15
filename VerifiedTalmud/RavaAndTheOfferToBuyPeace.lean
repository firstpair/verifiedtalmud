import VerifiedTalmud.Catalog
/-! 30b:6. Restrict the model to recognition of title and avoidance of litigation. First rule out the second motive. Rava accepts buying out litigation as a possible motive. The offer alone cannot identify which motive operated. -/
namespace Talmud.RavaAndTheOfferToBuyPeace
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "מאי", "בעית", "בהאי", "ארעא", "אמר", "ליה", "מפלניא", "זבינתה", "ואכלתיה", "שני", "חזקה", "אמר", "ליה", "פלניא", "גזלנא", "הוא", "אמר", "ליה", "והא", "אית", "לי", "סהדי", "דאתית", "באורתא", "ואמרת", "לי", "זבנה", "ניהלי", "א\"ל", "אמינא", "איזבון", "דינאי", "אמר", "רבא", "עביד", "איניש", "דזבין", "דיניה"]

abbrev explainsOffer (recognizes avoidsSuit : Bool) := recognizes || avoidsSuit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 10 = ["והא", "אית", "לי", "סהדי", "דאתית", "באורתא", "ואמרת", "לי", "זבנה", "ניהלי"]) ∧
    (explainsOffer t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 33).take 3 = ["אמינא", "איזבון", "דינאי"] ∧
     (words.drop 36).take 6 = ["אמר", "רבא", "עביד", "איניש", "דזבין", "דיניה"]) ∧
    (explainsOffer false true = true ∧ explainsOffer false true = explainsOffer true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaAndTheOfferToBuyPeace
