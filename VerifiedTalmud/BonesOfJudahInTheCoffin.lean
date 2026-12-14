import VerifiedTalmud.Catalog
/-! 7b:10. They rolled about in the coffin. The first flag says Moses prayed for him, the second that Judah’s confession is credited; before the prayer the bones had no rest. Judah’s confession led Reuben to confess; Moses asked that this be credited to him. With the prayer and the credit the bones rest. The attribution to Rabbi Yoḥanan stands at the end of the previous paragraph. -/
namespace Talmud.BonesOfJudahInTheCoffin
open Catalog

def words : List String := ["כל", "אותן", "שנים", "שהיו", "ישראל", "במדבר", "היו", "עצמותיו.", "של", "יהודה", "מגולגלין", "בארון", "עד", "שעמד", "משה", "ובקש", "עליו", "רחמים", "אמר", "לפניו", "רבש\"ע", "מי", "גרם", "לראובן", "שהודה", "יהודה", "וזאת", "ליהודה"]

abbrev bonesRest (mosesPrayed confessionCredited : Bool) : Bool := mosesPrayed && confessionCredited

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 12).take 3 = ["עד", "שעמד", "משה"]) else
  if p = «judah» then decide ((words.drop 8).take 3 = ["של", "יהודה", "מגולגלין"]) else
  if p = «reuben» then decide ((words.drop 21).take 3 = ["מי", "גרם", "לראובן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «moses» = true ∧
     inPassage «judah» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 6).take 6 = ["היו", "עצמותיו.", "של", "יהודה", "מגולגלין", "בארון"]) ∧
    (bonesRest false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «judah» = true ∧
     inPassage «reuben» = true ∧
     (words.drop 21).take 5 = ["מי", "גרם", "לראובן", "שהודה", "יהודה"]) ∧
    (bonesRest true true = true ∧ bonesRest p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BonesOfJudahInTheCoffin
