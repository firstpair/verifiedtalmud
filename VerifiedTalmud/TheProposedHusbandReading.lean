import VerifiedTalmud.Catalog
/-! 27b:15. The proposed parallel assumes that the water evaluates the wife. The baraita cited on 28a then requires the husband to be clear of the relevant offense. The continuation of the unfinished objection supplies this hypothesis. Under it the prerequisite fails and the wife’s evaluation cannot be assumed. -/
namespace Talmud.TheProposedHusbandReading
open Catalog

def words : List String := ["גמ׳", "אותו", "למאן", "אילימא", "לבעל", "בעל", "מאי", "עביד", "וכי", "תימא"]

abbrev tests282 (clearHusband evaluatesWife : Bool) := evaluatesWife = true → clearHusband = true

theorem textualCase (c : Bool) :
    ((words.drop 1).take 7 = ["אותו", "למאן", "אילימא", "לבעל", "בעל", "מאי", "עביד"]) ∧
    (tests282 c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    ((words.drop 8).take 2 = ["וכי", "תימא"]) ∧
    (tests282 false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheProposedHusbandReading
