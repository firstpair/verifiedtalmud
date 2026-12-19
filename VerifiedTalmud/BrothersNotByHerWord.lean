import VerifiedTalmud.Catalog
/-! 117a:1–2. Not by her word. Retracted. -/
namespace Talmud.BrothersNotByHerWord
open Catalog

def paragraph1 : List String := ["שאין", "האחין", "נכנסין", "לנחלה", "על", "פיה"]
def paragraph2 : List String := ["אמרו", "להם", "בית", "שמאי", "והלא", "מספר", "כתובה", "נלמוד", "שהוא", "כותב", "לה", "שאם", "תנשאי", "לאחר", "תטלי", "מה", "שכתוב", "ליכי", "וחזרו", "בית", "הלל", "להורות", "כדברי", "ב\"ש:"]

def words : List String := paragraph1 ++ paragraph2
abbrev retracted5235 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["שאין", "האחין", "נכנסין", "לנחלה", "על", "פיה"]) ∧
    (retracted5235 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["וחזרו", "בית", "הלל", "להורות", "כדברי", "ב\"ש:"]) ∧
    (retracted5235 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrothersNotByHerWord
