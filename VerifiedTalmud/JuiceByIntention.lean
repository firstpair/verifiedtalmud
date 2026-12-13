import VerifiedTalmud.Catalog
/-! 3a:8. The same spontaneous flow from two kinds of fruit. -/
namespace Talmud.JuiceByIntention
open Catalog

def words : List String := ["תנן", "אין", "סוחטין", "את", "הפירות", "להוציא", "מהן", "משקין", "ואם", "יצאו", "מעצמן", "אסורין", "רבי", "יהודה", "אומר", "אם", "לאוכלין", "היוצא", "מהן", "מותר", "ואם", "למשקין", "היוצא", "מהן", "אסור"]

def verdict (p0 : Person) (food : Bool) :=
  if p0 = «rabbi-yehudah-b-ilai» then words[if food then 19 else 24]? else none
theorem casesInText : verdict «rabbi-yehudah-b-ilai» true = some "מותר" ∧ verdict «rabbi-yehudah-b-ilai» false = some "אסור" ∧
    (words.drop 17).take 2 = (words.drop 22).take 2 ∧ words[9]? = some "יצאו" := by decide
theorem recover (food : Bool) :
    (verdict «rabbi-yehudah-b-ilai» food = some "מותר" ↔ food = true) ∧
    (verdict «rabbi-yehudah-b-ilai» food = some "אסור" ↔ food = false) := by
  cases food <;> decide

end Talmud.JuiceByIntention
