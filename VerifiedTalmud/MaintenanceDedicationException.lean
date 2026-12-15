import VerifiedTalmud.Catalog
/-! 6a:1–3. Use the proposed scriptural inclusion as an exception for unblemished animals given to Temple maintenance. Model the separate robbery objection by valuation at theft. Leave its resolution open. -/
namespace Talmud.MaintenanceDedicationException
open Catalog

def paragraph1 : List String := ["(ויקרא", "כב,", "כג)", "נדבה", "תעשה", "אותו", "זה", "קדשי", "בדק", "הבית", "ותנן", "המקדיש", "תמימין", "לבדק", "הבית", "אע\"פ", "שהוא", "בלא", "תעשה", "מה", "שעשה", "עשוי", "תיובתא", "דרבא"]
def paragraph2 : List String := ["אמר", "לך", "[רבא]", "ממקום", "שנתרבו", "בעלי", "מומין", "לגבי", "מזבח", "נתרבו", "תמימין", "לבדק", "הבית"]
def paragraph3 : List String := ["והרי", "גזל", "דרחמנא", "אמר", "(ויקרא", "יט,", "יג)", "לא", "תגזול", "ותנן", "הגוזל", "עצים", "ועשאן", "כלים", "צמר", "ועשאן", "בגדים", "משלם", "כשעת", "הגזילה", "תיובתא", "דרבא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev takesEffect (forbidden included : Bool) := !forbidden || included
abbrev compensation (original _finished : Nat) := original

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 23).take 1 = ["דרבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["אע\"פ", "שהוא", "בלא", "תעשה", "מה", "שעשה", "עשוי"] ∧
     (words.drop 33).take 4 = ["נתרבו", "תמימין", "לבדק", "הבית"]) ∧
    (takesEffect true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 10 = ["הגוזל", "עצים", "ועשאן", "כלים", "צמר", "ועשאן", "בגדים", "משלם", "כשעת", "הגזילה"]) ∧
    (a < b → compensation a b < b) := by
  refine ⟨by decide, ?_⟩
  unfold compensation; omega

end Talmud.MaintenanceDedicationException
