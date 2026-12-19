import VerifiedTalmud.Catalog
/-! 11a:3–5. Disputed. The flag says whether running; said nothing. -/
namespace Talmud.MinorFromMinorGirl
open Catalog

def paragraph3 : List String := ["מר", "סבר", "ילפינן", "קטן", "מקטנה", "ומר", "סבר", "לא", "ילפינן", "קטן", "מקטנה"]
def paragraph4 : List String := ["ואיבעית", "אימא", "מר", "אמר", "חדא", "ומר", "אמר", "חדא", "ולא", "פליגי:"]
def paragraph5 : List String := ["מתני׳", "ראה", "אותן", "רצין", "אחר", "מציאה", "אחר", "צבי", "שבור", "אחר", "גוזלות", "שלא", "פרחו", "ואמר", "זכתה", "לי", "שדי", "זכתה", "לו", "היה", "צבי", "רץ", "כדרכו", "או", "שהיו", "גוזלות", "מפריחין", "ואמר", "זכתה", "לי", "שדי", "לא", "אמר", "כלום:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev acquires5000 (running : Bool) : Bool := !running

theorem textualCase  :
    ((words.drop 0).take 5 = ["מר", "סבר", "ילפינן", "קטן", "מקטנה"]) ∧
    (acquires5000 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 4 = ["היה", "צבי", "רץ", "כדרכו"]) ∧
    (acquires5000 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorFromMinorGirl
