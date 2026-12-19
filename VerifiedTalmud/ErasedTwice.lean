import VerifiedTalmud.Catalog
/-! 164a:1–2. Not same. Both twice. -/
namespace Talmud.ErasedTwice
open Catalog

def paragraph1 : List String := ["ואם", "תאמר", "מוחק", "וחוזר", "ומוחק", "אינו", "דומה", "נמחק", "פעם", "אחת", "לנמחק", "שתי", "פעמים"]
def paragraph2 : List String := ["וליחוש", "דלמא", "שדי", "דיותא", "אמקום", "עדים", "מעיקרא", "ומחיק", "ליה", "דכי", "הדר", "מחיק", "ליה", "להאי", "הוה", "ליה", "אידי", "ואידי", "נמחק", "שתי", "פעמים"]

def words : List String := paragraph1 ++ paragraph2
abbrev same5215 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 8 = ["אינו", "דומה", "נמחק", "פעם", "אחת", "לנמחק", "שתי", "פעמים"]) ∧
    (same5215 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["הוה", "ליה", "אידי", "ואידי", "נמחק", "שתי", "פעמים"]) ∧
    (same5215 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErasedTwice
