import VerifiedTalmud.Catalog
/-! 35a:17. The suggested reconciliation allows a rabbinic restriction to be waived while retaining the Torah prohibition on digging. The aligned explanation takes the tools to mean that digging is necessary. No waiver of the lesser restriction removes that obstacle. -/
namespace Talmud.ToolRequiredToReachTheEruv
open Catalog

def words : List String := ["אפילו", "תימא", "כרבי", "לא", "צריכא", "דבעי", "מרא", "וחצינא"]

abbrev blocked (digging rabbinicRestriction waived : Bool) := digging || (rabbinicRestriction && !waived)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["כרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["אפילו", "תימא", "כרבי"]) ∧
    (blocked false r true = false ∧ blocked true r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["דבעי", "מרא", "וחצינא"]) ∧
    (blocked true r w = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.ToolRequiredToReachTheEruv
