import VerifiedTalmud.Catalog
/-! 35a:3. Two liabilities for the same blood. -/
namespace Talmud.ExudatePenalty
open Catalog

def words : List String := ["דתניא", "דם", "התמצית", "באזהרה", "רבי", "יהודה", "אומר", "בכרת"]

def verdict (p0 : Person) (minorityReading : Bool) :=
  if p0 = «rabbi-yehudah-b-ilai» then words[if minorityReading then 7 else 3]? else none
theorem casesInText : verdict «rabbi-yehudah-b-ilai» true = some "בכרת" ∧ verdict «rabbi-yehudah-b-ilai» false = some "באזהרה" ∧
    (words.drop 1).take 2 = ["דם","התמצית"] := by decide
theorem recover (minorityReading : Bool) :
    (verdict «rabbi-yehudah-b-ilai» minorityReading = some "בכרת" ↔ minorityReading = true) ∧
    (verdict «rabbi-yehudah-b-ilai» minorityReading = some "באזהרה" ↔ minorityReading = false) := by
  cases minorityReading <;> decide

end Talmud.ExudatePenalty
