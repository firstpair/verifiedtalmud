import VerifiedTalmud.Catalog
/-! 59a:1–3. Model the specific objection that construction below could weaken walls incorporating a stone gutter. Compare this structural objection alone, holding the possibility of damage fixed. No general building permission follows. -/
namespace Talmud.TheBuiltInGutterObjection
open Catalog

def paragraph1 : List String := ["תנן", "המזחילה", "יש", "לה", "חזקה", "בשלמא", "למאן", "דאמר", "הנך", "תרתי", "שפיר"]
def paragraph2 : List String := ["אלא", "למאן", "דאמר", "שאם", "רצה", "לבנות", "תחתיו", "בונה", "מאי", "נפקא", "ליה", "מינה"]
def paragraph3 : List String := ["הכא", "במזחילה", "של", "בנין", "עסקינן", "דאמר", "ליה", "לא", "ניחא", "לי", "דתיתרע", "אשיתאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev structuralGround (built risk : Bool) := built && risk

theorem textualCase (r : Bool) :
    ((words.drop 23).take 5 = ["הכא", "במזחילה", "של", "בנין", "עסקינן"] ∧
     (words.drop 30).take 5 = ["לא", "ניחא", "לי", "דתיתרע", "אשיתאי"]) ∧
    (structuralGround true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 14).take 9 = ["שאם", "רצה", "לבנות", "תחתיו", "בונה", "מאי", "נפקא", "ליה", "מינה"] ∧
     (words.drop 24).take 3 = ["במזחילה", "של", "בנין"]) ∧
    (structuralGround true r ≠ structuralGround false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheBuiltInGutterObjection
