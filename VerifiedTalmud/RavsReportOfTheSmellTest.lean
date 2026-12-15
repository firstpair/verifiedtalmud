import VerifiedTalmud.Catalog
/-! 146a:13. Rav Yehuda transmits the story in Rav’s name. The second occurrence of Rav after the second speech verb identifies the source. The speaker mentions a radish. The paragraph stops at his statement and records no answer from the woman. -/
namespace Talmud.RavsReportOfTheSmellTest
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מעשה", "באדם", "אחד", "שאמרו", "לו", "אשתו", "תותרנית", "היא", "ונכנס", "אחריה", "לחורבה", "לבודקה", "אמר", "לה", "ריח", "צנון", "אני", "מריח", "בגליל"]

abbrev transmission := («rav-yehudah-b-yechezkel»,«rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מעשה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "יהודה", "אמר", "רב", "מעשה"]) ∧
    (transmission.1 = «rav-yehudah-b-yechezkel» ∧ transmission.2 = «rav» ∧ transmission.1 ≠ transmission.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["ריח", "צנון", "אני", "מריח", "בגליל"]) ∧
    (words.reverse.take 5 = ["בגליל","מריח","אני","צנון","ריח"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavsReportOfTheSmellTest
