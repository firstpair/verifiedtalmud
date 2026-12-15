import VerifiedTalmud.Catalog
/-! 92a:14. Rabbi Abba spoke to Rabbi Yirmeya bar Abba, Rav’s student, whom the catalog lists as Rav Yirmeya bar Abba. Rav expounded them as Rabbi Yirmeya bar Abba did, not as the other opinions cited. -/
namespace Talmud.RavExpoundedAsYouDid
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אבא", "לרבי", "ירמיה", "בר", "אבא", "כי", "דריש", "להו", "רב", "להני", "קראי", "באגדתא", "כוותך", "דריש", "להו"]

abbrev spokeTo (a b : Person) : Bool := decide (a = «rabbi-abba») && decide (b = «rav-yirmeyah-b-abba»)
abbrev expoundedLike (p q : Person) : Bool := decide (p = «rav») && decide (q = «rav-yirmeyah-b-abba»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 5).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 11).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["אמר", "ליה", "רבי", "אבא", "לרבי", "ירמיה", "בר", "אבא"]) ∧
    (spokeTo «rabbi-abba» «rav-yirmeyah-b-abba» = true ∧ spokeTo «rav-yirmeyah-b-abba» «rabbi-abba» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 10 = ["כי", "דריש", "להו", "רב", "להני", "קראי", "באגדתא", "כוותך", "דריש", "להו"]) ∧
    (expoundedLike «rav» «rav-yirmeyah-b-abba» = true ∧ expoundedLike «rabbi-abba» «rav-yirmeyah-b-abba» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavExpoundedAsYouDid
