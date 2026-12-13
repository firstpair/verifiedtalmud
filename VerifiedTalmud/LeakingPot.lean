import VerifiedTalmud.Catalog
/-! 49b:1. A test for the size of a hole. -/
namespace Talmud.LeakingPot
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "כופף", "אזני", "קדרה", "לתוכה", "ומציף", "עליה", "מים", "ואם", "כונס", "בידוע", "שכונס", "משקה", "ואם", "לאו", "בידוע", "שמוציא", "משקה"]

def verdict (p0 : Person) (waterEnters : Bool) :=
  if p0 = «rabbi-yehudah-b-ilai» then words[if waterEnters then 13 else 18]? else none
theorem casesInText : verdict «rabbi-yehudah-b-ilai» true = some "שכונס" ∧ verdict «rabbi-yehudah-b-ilai» false = some "שמוציא" ∧
    words[14]? = words[19]? ∧ words[14]? = some "משקה" := by decide
theorem recover (waterEnters : Bool) :
    (verdict «rabbi-yehudah-b-ilai» waterEnters = some "שכונס" ↔ waterEnters = true) ∧
    (verdict «rabbi-yehudah-b-ilai» waterEnters = some "שמוציא" ↔ waterEnters = false) := by
  cases waterEnters <;> decide

end Talmud.LeakingPot
