import VerifiedTalmud.Catalog
/-! 53b:1. Rav Yosef was blind (as the English explains), so he learned of Rava’s practice only because they told him. The first flag marks seeing it himself, the second being told; with the first false, he knows only if told. Rav Yosef blessed Rava, whose conduct toward his teacher had been reported to him. -/
namespace Talmud.RavaWalkingBackwards
open Catalog

def words : List String := ["אמרו", "ליה", "לרב", "יוסף", "הכי", "עביד", "רבא", "אמר", "ליה", "יהא", "רעוא", "דתרום", "רישך", "אכולה", "כרכא"]

abbrev learnsOf (seesHimself told : Bool) : Bool := seesHimself || told
abbrev blessedBy (p : Person) : Person := if p = «rav-yosef-b-chiyya» then «rava» else p

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 4).take 3 = ["הכי", "עביד", "רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אמרו", "ליה", "לרב", "יוסף", "הכי", "עביד", "רבא"]) ∧
    (learnsOf false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["יהא", "רעוא", "דתרום", "רישך", "אכולה", "כרכא"]) ∧
    (blessedBy «rav-yosef-b-chiyya» = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaWalkingBackwards
