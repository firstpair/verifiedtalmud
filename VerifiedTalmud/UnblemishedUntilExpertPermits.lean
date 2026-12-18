import VerifiedTalmud.Catalog
/-! 26a:1. The flag says whether an expert permitted it. Until permitted, it is called unblemished. -/
namespace Talmud.UnblemishedUntilExpertPermits
open Catalog

def words : List String := ["הא", "בעל", "מום", "שרי", "אע\"פ", "שלא", "התירו", "מומחה", "תנא", "כל", "היכא", "דלא", "התירו", "מומחה", "תם", "קרי", "ליה"]

abbrev calledUnblemished2890 (expertPermitted : Bool) : Bool := !expertPermitted

theorem textualCase  :
    ((words.drop 0).take 8 = ["הא", "בעל", "מום", "שרי", "אע\"פ", "שלא", "התירו", "מומחה"]) ∧
    (calledUnblemished2890 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["תנא", "כל", "היכא", "דלא", "התירו", "מומחה", "תם", "קרי", "ליה"]) ∧
    (calledUnblemished2890 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnblemishedUntilExpertPermits
