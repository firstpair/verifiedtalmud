import VerifiedTalmud.Catalog
/-! 20a:1–2. A true flag records the explanation that he meant something other than the sacred sense. A true flag records the explanation that he meant his first wife, whom he divorced. -/
namespace Talmud.VowsExplainedAway
open Catalog

def paragraph1 : List String := ["מתני׳", "נדר", "בחרם", "ואמר", "לא", "נדרתי", "אלא", "בחרמו", "של", "ים", "בקרבן", "ואמר", "לא", "נדרתי", "אלא", "בקרבנות", "של", "מלכים"]
def paragraph2 : List String := ["הרי", "עצמי", "קרבן", "ואמר", "לא", "נדרתי", "אלא", "בעצם", "שהנחתי", "לי", "להיות", "נודר", "בו:", "קונם", "אשתי", "נהנית", "לי", "ואמר", "לא", "נדרתי", "אלא", "באשתי", "הראשונה", "שגירשתי"]

def words : List String := paragraph1 ++ paragraph2
abbrev vowBinds (meantSomethingElse : Bool) := !meantSomethingElse
abbrev wifeForbidden (meantDivorcedFirstWife : Bool) := !meantDivorcedFirstWife

theorem textualCase (m : Bool) :
    ((words.drop 4).take 6 = ["לא", "נדרתי", "אלא", "בחרמו", "של", "ים"]) ∧
    (vowBinds m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 36).take 6 = ["לא", "נדרתי", "אלא", "באשתי", "הראשונה", "שגירשתי"]) ∧
    (wifeForbidden m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.VowsExplainedAway
