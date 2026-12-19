import VerifiedTalmud.Catalog
/-! 99a:9. Present. Yes. -/
namespace Talmud.RelyingOnFerry
open Catalog

def words : List String := ["אי", "הכי", "מאי", "למימרא", "לא", "צריכא", "דאיכא", "גזייתא", "מהו", "דתימא", "לא", "סמכא", "דעתיה", "דלמא", "קיימא", "התם", "ולא", "אתיא", "אזלא", "להדיא", "קמ\"ל", "דסמכא", "דעתיה"]

abbrev relies4721 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 2 = ["דאיכא", "גזייתא"]) ∧
    (relies4721 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["קמ\"ל", "דסמכא", "דעתיה"]) ∧
    (relies4721 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyingOnFerry
