import VerifiedTalmud.Catalog
/-! 13b:16. Days of Adar; the reading may fall on the 11th through the 15th. Not earlier and not later: exactly five days in the month qualify. -/
namespace Talmud.MegillahReadFromTheEleventhToTheFifteenth
open Catalog

def words : List String := ["תנן", "התם", "מגילה", "נקראת", "באחד", "עשר", "ובשנים", "עשר", "ובשלשה", "עשר", "ובארבעה", "עשר", "ובחמשה", "עשר", "לא", "פחות", "ולא", "יותר"]

abbrev readingDay (d : Nat) : Bool := 11 ≤ d && d ≤ 15

theorem textualCase  :
    ((words.drop 2).take 12 = ["מגילה", "נקראת", "באחד", "עשר", "ובשנים", "עשר", "ובשלשה", "עשר", "ובארבעה", "עשר", "ובחמשה", "עשר"]) ∧
    (readingDay 11 = true ∧ readingDay 15 = true ∧ readingDay 14 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["לא", "פחות", "ולא", "יותר"]) ∧
    (readingDay 10 = false ∧ readingDay 16 = false ∧ ((List.range 31).filter readingDay).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MegillahReadFromTheEleventhToTheFifteenth
