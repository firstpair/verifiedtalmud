import VerifiedTalmud.Catalog
/-! 44a:13. Limit the first list to the location in the scriptural quotation. Compare the two location lists only. -/
namespace Talmud.SequenceOfAddressesAndAppointments
open Catalog

def words : List String := ["(דברים", "כ,", "ט)", "והיה", "ככלות", "השוטרים", "לדבר", "אל", "העם", "ופקדו", "שרי", "צבאות", "בראש", "העם", "ובעקיבו", "של", "עם", "מעמידין", "זקיפין", "לפניהם", "ואחרים", "מאחוריהם", "וכשילין", "של", "ברזל", "בידיהן", "וכל", "המבקש", "לחזור", "הרשות", "בידו", "לקפח", "את", "שוקיו"]

inductive Place where | front | rear deriving DecidableEq
abbrev cited := [Place.front]
abbrev expanded := cited ++ [Place.rear]

theorem textualCase  :
    ((words.drop 3).take 11 = ["והיה", "ככלות", "השוטרים", "לדבר", "אל", "העם", "ופקדו", "שרי", "צבאות", "בראש", "העם"]) ∧
    (Place.front ∈ cited ∧ Place.rear ∉ cited) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["בראש", "העם", "ובעקיבו", "של", "עם"]) ∧
    (expanded.take cited.length = cited ∧ expanded.drop cited.length = [.rear]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SequenceOfAddressesAndAppointments
