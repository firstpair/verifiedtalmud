import VerifiedTalmud.Catalog
/-! 40a:13–14. The first flag marks that lots were drawn, the second that the rites were done in order, the third Rabbi Shimon’s view. For Rabbi Shimon bar Yoḥai the rite is valid even without lots. The flags are as before. For Rabbi Yehuda the order is not indispensable, but the lots themselves are. -/
namespace Talmud.LotsIndispensableButNotTheirOrder
open Catalog

def paragraph13 : List String := ["אלא", "הא", "מני", "רבי", "שמעון", "היא", "דאמר", "הגרלה", "לא", "מעכבא"]
def paragraph14 : List String := ["ואיבעית", "אימא", "לעולם", "רבי", "יהודה", "היא", "ונהי", "דבסדרא", "לא", "מעכבא", "הגרלה", "מיהא", "מעכבא"]

def words : List String := paragraph13 ++ paragraph14
abbrev valid (lotsDrawn shimon : Bool) : Bool := shimon || lotsDrawn

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["רבי", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["רבי", "שמעון", "היא", "דאמר", "הגרלה", "לא", "מעכבא"]) ∧
    (valid l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 7 = ["ונהי", "דבסדרא", "לא", "מעכבא", "הגרלה", "מיהא", "מעכבא"]) ∧
    (valid l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LotsIndispensableButNotTheirOrder
