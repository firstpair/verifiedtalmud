import VerifiedTalmud.Catalog
/-! 45b:1–2. Sotah. Cosmetics. -/
namespace Talmud.SotahDisprovesPriestlyYouths
open Catalog

def paragraph1 : List String := ["שמא", "יתגרו", "בה", "פרחי", "כהונה", "אמר", "לו", "לדבריך", "סוטה", "תוכיח", "דכתיב", "בה", "(במדבר", "ה,", "יח)", "והעמידה", "לפני", "ה'", "ולא", "חיישינן", "שמא", "יתגרו", "בה", "פרחי", "כהונה"]
def paragraph2 : List String := ["אמר", "להן", "זו", "כוחלת", "ופוקסת", "זו", "אינה", "כוחלת", "ופוקסת:"]

def words : List String := paragraph1 ++ paragraph2
abbrev concern5582 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 3 = ["לדבריך", "סוטה", "תוכיח"]) ∧
    (concern5582 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["זו", "כוחלת", "ופוקסת", "זו", "אינה", "כוחלת", "ופוקסת:"]) ∧
    (concern5582 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SotahDisprovesPriestlyYouths
