import VerifiedTalmud.Catalog
/-! 53a:8–9. The flag says whether by tent. No. -/
namespace Talmud.BarleyBoneNotByTent
open Catalog

def paragraph8 : List String := ["על", "אלו", "הנזיר", "מגלח:", "על", "אלו", "דרישא", "למעוטי", "עצם", "כשעורה", "דעל", "מגעו", "ועל", "משאו", "אין", "ועל", "אהילו", "לא", "ועל", "אלו", "דסיפא", "למעוטי", "אבן", "הסכוכית:"]
def paragraph9 : List String := ["וחצי", "קב", "עצמות:"]

def words : List String := paragraph8 ++ paragraph9
abbrev shaves4120 (tent : Bool) : Bool := !tent

theorem textualCase  :
    ((words.drop 10).take 5 = ["דעל", "מגעו", "ועל", "משאו", "אין"]) ∧
    (shaves4120 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["ועל", "אהילו", "לא"]) ∧
    (shaves4120 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarleyBoneNotByTent
