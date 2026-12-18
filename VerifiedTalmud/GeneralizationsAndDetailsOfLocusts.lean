import VerifiedTalmud.Catalog
/-! 65a:10. The flag says whether the species is of the kind named. Others of the same kind. -/
namespace Talmud.GeneralizationsAndDetailsOfLocusts
open Catalog

def words : List String := ["דבי", "ר'", "ישמעאל", "תנא", "אלו", "כללי", "כללות", "ואלו", "פרטי", "פרטות", "ארבה", "זה", "גובאי", "למינו", "להביא"]

abbrev included2627 (sameKind : Bool) : Bool := sameKind

theorem textualCase  :
    ((words.drop 4).take 6 = ["אלו", "כללי", "כללות", "ואלו", "פרטי", "פרטות"]) ∧
    (included2627 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ארבה", "זה", "גובאי", "למינו", "להביא"]) ∧
    (included2627 true = true ∧ included2627 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralizationsAndDetailsOfLocusts
