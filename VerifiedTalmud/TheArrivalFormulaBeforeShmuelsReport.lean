import VerifiedTalmud.Catalog
/-! 62a:28. The two opening words introduce the arrival. The four words naming the transmitter intervene before the speech verb. Only the introductory formula is present. The substance of the report begins on 62b. -/
namespace Talmud.TheArrivalFormulaBeforeShmuelsReport
open Catalog

def words : List String := ["כי", "אתא", "רב", "שמואל", "בר", "יהודה", "אמר"]

abbrev arrival106 := words.take 2
abbrev speaker106 := (words.drop 2).take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 2).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 0).take 2 = ["כי", "אתא"] ∧
     (words.drop 2).take 4 = ["רב", "שמואל", "בר", "יהודה"] ∧
     (words.drop 6).take 1 = ["אמר"]) ∧
    (arrival106.length = 2 ∧ speaker106.length = 4 ∧ arrival106 ++ speaker106 = words.take 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 2).take 5 = ["רב", "שמואל", "בר", "יהודה", "אמר"]) ∧
    (words.drop (arrival106.length + speaker106.length) = [words.getLast!] ∧ words.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheArrivalFormulaBeforeShmuelsReport
