import VerifiedTalmud.Catalog
/-! 107b:1–4. If the two precedents already establish the rule for sprinkling, its separate statement adds no necessary premise for that conclusion. The answer treats this verse as necessary and rejects the proposed route through the common feature. -/
namespace Talmud.TheRedundancyObjectionToACommonFeature
open Catalog

def paragraph1 : List String := ["תיתי", "מבינייא"]
def paragraph2 : List String := ["א\"כ", "לא", "יאמר", "בזריקה", "ותיתי", "מבינייא"]
def paragraph3 : List String := ["ותיתי", "משחיטה", "מה", "לשחיטה", "שכן", "נפסלת", "שלא", "לשם", "אוכלין", "בפסח", "תיתי", "מהעלאה", "מה", "להעלאה", "שכן", "ישנה", "במנחה", "ותיתי", "מבינייא"]
def paragraph4 : List String := ["להכי", "כתיב", "קרא", "למימר", "דלא", "אתא", "מבינייא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev needed118 (fromPair stated : Bool) := stated && !fromPair

theorem textualCase  :
    ((words.drop 0).take 2 = ["תיתי", "מבינייא"] ∧
     (words.drop 2).take 6 = ["א\"כ", "לא", "יאמר", "בזריקה", "ותיתי", "מבינייא"]) ∧
    (needed118 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 7 = ["להכי", "כתיב", "קרא", "למימר", "דלא", "אתא", "מבינייא"]) ∧
    (needed118 p true = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheRedundancyObjectionToACommonFeature
