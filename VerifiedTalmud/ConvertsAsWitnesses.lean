import VerifiedTalmud.Catalog
/-! 88a:17. Then the verse. Not by fathers’ testimony. -/
namespace Talmud.ConvertsAsWitnesses
open Catalog

def words : List String := ["דאי", "סלקא", "דעתך", "גר", "פסול", "לעדות", "לכתוב", "רחמנא", "לא", "יומתו", "אבות", "על", "בניהם", "לכדאמרינן", "לא", "יומתו", "בעדות", "בנים", "ונכתוב", "רחמנא", "ובנים", "לא", "יומתו", "על", "אבות", "דשמעת", "מינה", "תרי", "חדא", "לא", "יומתו", "בנים", "בעדות", "אבות", "ואידך", "לא", "יומתו", "על", "פי", "בנים", "שאין", "להם", "חייס", "אבות"]

abbrev valid4171 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["דאי", "סלקא", "דעתך", "גר", "פסול", "לעדות"]) ∧
    (valid4171 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["לא", "יומתו", "בנים", "בעדות", "אבות"]) ∧
    (valid4171 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsAsWitnesses
