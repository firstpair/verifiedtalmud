import VerifiedTalmud.Catalog
/-! 31b:5–6. The flags mark Rabbi Yehuda’s view, an old etrog and a green one. The first tanna disqualifies an old etrog and Rabbi Yehuda deems it fit; this refutes Rava. Rabbi Meir deems it fit and Rabbi Yehuda unfit, because the fruit has not ripened. -/
namespace Talmud.OldEtrogAndGreenEtrog
open Catalog

def paragraph5 : List String := ["ת\"ש", "אתרוג", "הישן", "פסול", "ורבי", "יהודה", "מכשיר", "תיובתא", "דרבא", "תיובתא"]
def paragraph6 : List String := ["ולא", "בעי", "הדר", "והא", "אנן", "תנן", "הירוק", "ככרתי", "רבי", "מאיר", "מכשיר", "ורבי", "יהודה", "פוסל", "לאו", "משום", "דבעי", "הדר", "לא", "משום", "דלא", "גמר", "פירא"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitEtrog (yehudaView old green : Bool) : Bool := if yehudaView then !green else !old

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["אתרוג", "הישן", "פסול", "ורבי", "יהודה", "מכשיר"]) ∧
    (fitEtrog true true false = true ∧ fitEtrog false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["הירוק", "ככרתי", "רבי", "מאיר", "מכשיר", "ורבי", "יהודה", "פוסל"]) ∧
    (fitEtrog true false true = false ∧ fitEtrog false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldEtrogAndGreenEtrog
