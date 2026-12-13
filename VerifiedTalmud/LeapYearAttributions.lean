import VerifiedTalmud.Catalog
/-! 15a:6. Two accounts of one question about a leap year. -/
namespace Talmud.LeapYearAttributions
open Catalog

def words : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "ואמרי", "לה", "ר'", "יוחנן", "מרבי", "ינאי", "היתה", "שנה", "מעוברת", "מהו", "א\"ל", "הלך", "אחר", "רוב", "שנים"]

def reports := [(«rava»,«rav-nachman-b-yaakov»),(«rabbi-yochanan-b-napacha»,«rabbi-yannai»)]
def answer (a b : Person) := if (a,b) ∈ reports then words.drop 16 else []
theorem invariant : answer «rava» «rav-nachman-b-yaakov» = answer «rabbi-yochanan-b-napacha» «rabbi-yannai» ∧ answer «rabbi-yochanan-b-napacha» «rabbi-yannai» = ["הלך","אחר","רוב","שנים"] := by decide
theorem crossed : answer «rava» «rabbi-yannai» = [] ∧ answer «rabbi-yochanan-b-napacha» «rav-nachman-b-yaakov» = [] := by decide
theorem unique (a b c : Person) (h : (a,b) ∈ reports) (g : (a,c) ∈ reports) : b = c := by
  simp [reports] at h g
  have d : «rava» ≠ «rabbi-yochanan-b-napacha» := by decide
  grind

end Talmud.LeapYearAttributions
