import VerifiedTalmud.Catalog
/-! 20b:5–6. The first flag marks a mitzva bound to set times, the second a mitzva that is supplication for mercy. Prayer is a request for mercy, which women also need, so it binds them whatever its times. The first flag marks the juxtaposition to Torah study, from which women are exempt, the second that the mishna overrides it. The mishna teaches that women are nevertheless obligated in mezuza. -/
namespace Talmud.WomenPrayAndFixMezuzot
open Catalog

def paragraph5 : List String := ["וחייבין", "בתפלה:", "דרחמי", "נינהו", "מהו", "דתימא", "הואיל", "וכתיב", "בה", "(תהלים", "נה,", "יח)", "ערב", "ובקר", "וצהרים", "כמצות", "עשה", "שהזמן", "גרמא", "דמי", "קמ\"ל:"]
def paragraph6 : List String := ["ובמזוזה:", "פשיטא", "מהו", "דתימא", "הואיל", "ואתקש", "לתלמוד", "תורה", "קמשמע", "לן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev obligated (timeBound mercy : Bool) : Bool := !timeBound || mercy
abbrev exemptByAnalogy (juxtaposed overridden : Bool) : Bool := juxtaposed && !overridden

theorem textualCase (t : Bool) :
    ((words.drop 2).take 4 = ["דרחמי", "נינהו", "מהו", "דתימא"]) ∧
    (obligated t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 25).take 4 = ["הואיל", "ואתקש", "לתלמוד", "תורה"]) ∧
    (exemptByAnalogy true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenPrayAndFixMezuzot
