import VerifiedTalmud.Catalog
/-! 13a:6–8. Record the direction of agreement that Rav Yosef states. Rav Yosef confirms to Abaye that he meant it precisely. Rabbi Yehuda does not adopt the view of Rabbi Yehuda HaNasi. -/
namespace Talmud.RabbiFollowsRabbiYehuda
open Catalog

def paragraph6 : List String := ["אמר", "רב", "יוסף", "רבי", "היא", "וסבר", "לה", "כר'", "יהודה"]
def paragraph7 : List String := ["א\"ל", "אביי", "דוקא", "קאמר", "מר", "רבי", "סבר", "לה", "כר'", "יהודה", "אבל", "רבי", "יהודה", "לא", "סבר", "לה", "כרבי", "או", "דלמא", "מדרבי", "סבר", "לה", "כרבי", "יהודה", "אף", "רבי", "יהודה", "סבר", "לה", "נמי", "כרבי", "מיהו", "אורחא", "דמילתא", "קתני", "למימר", "דתלמיד", "סבר", "לה", "כרביה"]
def paragraph8 : List String := ["א\"ל", "אין", "דוקא", "קאמינא", "רבי", "סבר", "לה", "כרבי", "יהודה", "אבל", "ר'", "יהודה", "לא", "סבר", "לה", "כרבי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev follows (p : Person) : Option Person := if p = «rabi» then some «rabbi-yehudah-b-ilai» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rabi» then decide ((words.drop 3).take 2 = ["רבי", "היא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יוסף", "רבי", "היא"]) ∧
    (follows «rabi» = some «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 4 = ["לא", "סבר", "לה", "כרבי"]) ∧
    (follows «rabbi-yehudah-b-ilai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiFollowsRabbiYehuda
