import VerifiedTalmud.Catalog
/-! 90b:7. Carrying between level roofs is permitted; the model shows carrying from roof to courtyard still barred. It is a rabbinic decree resting on Rav Yitzḥak bar Avdimi’s principle; the decree applies where confusion is feared. -/
namespace Talmud.RoofToCourtyardDecree
open Catalog

def words : List String := ["ורב", "אליבא", "דר\"מ", "ליטלטלי", "מגג", "לחצר", "גזירה", "משום", "דרב", "יצחק", "בר", "אבדימי"]

abbrev mayCarry (levelRoofs roofToCourtyard : Bool) := levelRoofs && !roofToCourtyard
abbrev decreed (wouldBePermitted riskOfConfusion : Bool) := wouldBePermitted && riskOfConfusion

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 8).take 4 = ["דרב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 3).take 3 = ["ליטלטלי", "מגג", "לחצר"]) ∧
    (mayCarry true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 6).take 6 = ["גזירה", "משום", "דרב", "יצחק", "בר", "אבדימי"]) ∧
    (decreed true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RoofToCourtyardDecree
