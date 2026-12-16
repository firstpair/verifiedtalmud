import VerifiedTalmud.Catalog
/-! 69b:5. The following explanation distinguishes the disputed intermediate class from the two agreed extremes. The first flag marks acceptance of the analogy to earlier generations by Beit Shammai. On the reading attributed to Beit Hillel the lower threshold alone cannot establish the disqualification in this case. -/
namespace Talmud.TheTwoHousesAndTheDisputedAgeClass
open Catalog

def words : List String := ["ת\"ר", "המסוללת", "בבנה", "קטן", "והערה", "בה", "בית", "שמאי", "אומרים", "פסלה", "מן", "הכהונה", "ובית", "הלל", "מכשירין"]

abbrev disqualified816 (earlierAnalogy lowerReached upperReached : Bool) := upperReached || (lowerReached && earlierAnalogy)

theorem textualCase (l u : Bool) :
    ((words.drop 6).take 9 = ["בית", "שמאי", "אומרים", "פסלה", "מן", "הכהונה", "ובית", "הלל", "מכשירין"]) ∧
    (disqualified816 true l u ≠ disqualified816 false l u ↔ l = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (l u : Bool) :
    ((words.drop 12).take 3 = ["ובית", "הלל", "מכשירין"]) ∧
    (disqualified816 false l u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

end Talmud.TheTwoHousesAndTheDisputedAgeClass
