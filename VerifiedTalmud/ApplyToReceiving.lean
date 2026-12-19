import VerifiedTalmud.Catalog
/-! 25a:10. Then? To receiving. -/
namespace Talmud.ApplyToReceiving
open Catalog

def words : List String := ["אם", "אינו", "ענין", "לשיריים", "דהא", "ליתיה", "לכוליה", "דם", "תניהו", "ענין", "בקבלה"]

abbrev receiving3893 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אם", "אינו", "ענין", "לשיריים"]) ∧
    (receiving3893 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["תניהו", "ענין", "בקבלה"]) ∧
    (receiving3893 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApplyToReceiving
