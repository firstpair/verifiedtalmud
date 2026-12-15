import VerifiedTalmud.Catalog
/-! 52b:10. He offers an additional proof text. The citation is Ezekiel 36:27. The earlier argument is outside this line. Four words about placing the spirit within the people precede the abbreviation for the continuation. The edition expands the quotation. -/
namespace Talmud.PappaAddsTheVerseOnSpirit
open Catalog

def words : List String := ["רב", "פפא", "אמר", "אף", "מהאי", "נמי", "(יחזקאל", "לו,", "כז)", "ואת", "רוחי", "אתן", "בקרבכם", "וגו'"]

abbrev sourceVerse : Person × Nat × Nat := («rav-pappa»,36,27)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["רב", "פפא", "אמר", "אף", "מהאי", "נמי"]) ∧
    (sourceVerse = («rav-pappa»,36,27) ∧ words.take 6 = ["רב","פפא","אמר","אף","מהאי","נמי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["ואת", "רוחי", "אתן", "בקרבכם"]) ∧
    ((words.drop 9).take 4 = ["ואת","רוחי","אתן","בקרבכם"] ∧ words.length = 14) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaAddsTheVerseOnSpirit
