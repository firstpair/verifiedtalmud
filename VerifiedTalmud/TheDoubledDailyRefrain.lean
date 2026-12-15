import VerifiedTalmud.Catalog
/-! 99b:1. The first six words consist of the same three-word exhortation twice. The concluding clauses contrast labor here with Torah working for him elsewhere. Both use the same locative word. -/
namespace Talmud.TheDoubledDailyRefrain
open Catalog

def words : List String := ["זמר", "בכל", "יום", "זמר", "בכל", "יום", "אמר", "רב", "יצחק", "בר", "אבודימי", "מאי", "קרא", "שנאמר", "(משלי", "טז,", "כו)", "נפש", "עמל", "עמלה", "לו", "כי", "אכף", "עליו", "פיהו", "הוא", "עמל", "במקום", "זה", "ותורתו", "עומלת", "לו", "במקום", "אחר"]

abbrev refrain := words.take 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 7).take 4 = ["רב", "יצחק", "בר", "אבודימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 0).take 6 = ["זמר", "בכל", "יום", "זמר", "בכל", "יום"]) ∧
    (words.take 6 = refrain ++ refrain ∧ refrain.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 25).take 9 = ["הוא", "עמל", "במקום", "זה", "ותורתו", "עומלת", "לו", "במקום", "אחר"]) ∧
    (words.count "במקום" = 2 ∧ words.reverse.take 2 = ["אחר","במקום"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDoubledDailyRefrain
