import VerifiedTalmud.Catalog
/-! 19b:16. The opening marker is followed by a two-word request for the source. The edition supplies the background about selling attached produce. The four remaining tokens name Rabbi Yosei bar Ḥanina. No words of his answer occur in this fragment. -/
namespace Talmud.YoseiBarHaninaIntroducesTheSource
open Catalog

def words : List String := ["גמ׳", "מנהני", "מילי", "אמר", "רבי", "יוסי", "בר", "חנינא"]

abbrev attribution : Person × List String := («rabbi-yose-b-chanina»,words.drop 4)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 1).take 2 = ["מנהני", "מילי"]) ∧
    ((words.drop 1).take 2 = ["מנהני","מילי"] ∧ words[3]? = some "אמר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) ∧
    (attribution = («rabbi-yose-b-chanina»,["רבי","יוסי","בר","חנינא"]) ∧ (words.drop 8).isEmpty = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseiBarHaninaIntroducesTheSource
