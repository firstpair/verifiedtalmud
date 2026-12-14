import VerifiedTalmud.Catalog
/-! 64b:14. Rabbi Anani bar Sason has no catalog entry. Rav, whose view fits the Mishnah, is not modeled. Its source is a tanna, who may disagree with the Mishnah. -/
namespace Talmud.TannaWhoDisagrees
open Catalog

def words : List String := ["תנן", "בכבול", "ובפאה", "נכרית", "לחצר", "בשלמא", "לרב", "ניחא", "אלא", "לרבי", "ענני", "בר", "ששון", "קשיא", "רבי", "ענני", "בר", "ששון", "משמיה", "דמאן", "קאמר", "ליה", "משמיה", "דר'", "ישמעאל", "בר", "יוסי", "רבי", "ישמעאל", "בר", "יוסי", "תנא", "הוא", "ופליג"]

abbrev citedSource (reported : Bool) : Option Person := if reported then some «rabbi-yishmael-b-yose» else none
abbrev mayDisagreeWithMishnah (isTanna : Bool) := isTanna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 24).take 3 = ["ישמעאל", "בר", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 28).take 6 = ["ישמעאל", "בר", "יוסי", "תנא", "הוא", "ופליג"]) ∧
    (citedSource true = some «rabbi-yishmael-b-yose») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 1).take 4 = ["בכבול", "ובפאה", "נכרית", "לחצר"] ∧
     (words.drop 31).take 3 = ["תנא", "הוא", "ופליג"]) ∧
    (mayDisagreeWithMishnah t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TannaWhoDisagrees
