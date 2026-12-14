import VerifiedTalmud.Catalog
/-! 13a:13–14. The flags select Rabbi Yehuda HaNasi’s view, say the sinner repented, and say the sin is against the day itself. Abaye assigns one baraita to Rabbi, for whom the day atones even without repentance, and the other to Rabbi Yehuda. Rava assigns both to Rabbi, who concedes that the day does not atone for the karet of the day itself without repentance. -/
namespace Talmud.YomKippurForTheUnrepentant
open Catalog

def paragraph13 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "רבי", "והא", "רבי", "יהודה"]
def paragraph14 : List String := ["רבא", "אמר", "הא", "והא", "רבי", "ומודה", "רבי", "בכרת", "דיומא", "דאי", "לא", "תימא", "הכי", "כרת", "דיום", "הכפורים", "לרבי", "לית", "ליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev atones (rabbiView repented againstTheDay : Bool) : Bool := repented || (rabbiView && !againstTheDay)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rabi» then decide ((words.drop 4).take 3 = ["הא", "רבי", "והא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["והא", "רבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 9).take 3 = ["רבא", "אמר", "הא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["לא", "קשיא", "הא", "רבי", "והא", "רבי", "יהודה"]) ∧
    (atones true false false = true ∧ atones false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["ומודה", "רבי", "בכרת", "דיומא"]) ∧
    (atones true false true = false ∧ atones true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YomKippurForTheUnrepentant
