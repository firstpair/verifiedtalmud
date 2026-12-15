import VerifiedTalmud.Catalog
/-! 43a:14. The first flag says he is modest, the second that it is morning. Rav Yehuda was modest and did not remove his cloak all day, so he blessed only in the morning. The first flag says he takes off night clothing, the second that he puts on day clothing. The blessing comes at that change. -/
namespace Talmud.RavYehudaTheModestBlessesInTheMorning
open Catalog

def words : List String := ["אי", "הכי", "כל", "שעתא", "נמי", "רב", "יהודה", "איניש", "צניעא", "הוה", "ולא", "שרי", "ליה", "לגלימיה", "כוליה", "יומא", "ומאי", "שנא", "מצפרא", "כי", "משני", "מכסות", "לילה", "לכסות", "יום"]

abbrev blessesEachTime (modest morning : Bool) : Bool := !modest || morning
abbrev changesGarment (nightGarment dayGarment : Bool) : Bool := nightGarment && dayGarment

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 5 = ["רב", "יהודה", "איניש", "צניעא", "הוה"]) ∧
    (blessesEachTime true m = m ∧ blessesEachTime false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 6 = ["כי", "משני", "מכסות", "לילה", "לכסות", "יום"]) ∧
    (changesGarment true d = d ∧ changesGarment false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavYehudaTheModestBlessesInTheMorning
