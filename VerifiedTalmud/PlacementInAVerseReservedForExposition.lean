import VerifiedTalmud.Catalog
/-! 55a:8–9. The question favors matching penalty classes. The reply allows a verse wholly reserved for exposition to carry another derivation. These are two local grounds for placement. Hold the availability of the expository ground fixed and compare the two placements. -/
namespace Talmud.PlacementInAVerseReservedForExposition
open Catalog

def paragraph8 : List String := ["מכדי", "בהמה", "מחייבי", "מיתות", "ב\"ד", "היא", "למה", "לי", "דכתיב", "להעראה", "דידה", "גבי", "חייבי", "כריתות", "לכתביה", "גבי", "חייבי", "מיתות", "בית", "דין", "וליגמור", "חייבי", "מיתות", "בית", "דין", "מחייבי", "מיתות", "בית", "דין"]
def paragraph9 : List String := ["הואיל", "וכוליה", "קרא", "לדרשא", "הוא", "דאתי", "כתיבא", "נמי", "מילתא", "דדרשא"]

def words : List String := paragraph8 ++ paragraph9
abbrev explains1938 (same expository : Bool) := same || expository

theorem textualCase (s e : Bool) :
    ((words.drop 14).take 6 = ["לכתביה", "גבי", "חייבי", "מיתות", "בית", "דין"] ∧
     (words.drop 29).take 6 = ["הואיל", "וכוליה", "קרא", "לדרשא", "הוא", "דאתי"]) ∧
    (explains1938 s e ≠ s ↔ s = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 35).take 4 = ["כתיבא", "נמי", "מילתא", "דדרשא"]) ∧
    (explains1938 true e = explains1938 false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PlacementInAVerseReservedForExposition
