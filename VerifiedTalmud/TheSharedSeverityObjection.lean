import VerifiedTalmud.Catalog
/-! 77b:15–18. Represent both precedents as covering both sexes and sharing an aspect of karet, despite their distinct features. Hold the proposed coverage of both sexes fixed and remove the common severity from the target. This tests the objection without deciding the law. -/
namespace Talmud.TheSharedSeverityObjection
open Catalog

def paragraph15 : List String := ["מה", "לעריות", "שכן", "כרת", "ממזר", "יוכיח"]
def paragraph16 : List String := ["מה", "לממזר", "שכן", "אינו", "ראוי", "לבא", "בקהל", "לעולם", "עריות", "יוכיחו", "וחזר", "הדין"]
def paragraph17 : List String := ["לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאסורין", "ואחד", "זכרים", "ואחד", "נקבות", "אף", "אני", "אביא", "מצרי", "ומצרית", "שיהיו", "אסורין", "אחד", "זכרים", "ואחד", "נקבות"]
def paragraph18 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "כרת"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev supports (bothSexes severe requireSeverity : Bool) := bothSexes && (!requireSeverity || severe)

theorem textualCase (r : Bool) :
    ((words.drop 18).take 10 = ["לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה"] ∧
     (words.drop 28).take 8 = ["הצד", "השוה", "שבהן", "שאסורין", "ואחד", "זכרים", "ואחד", "נקבות"]) ∧
    (supports true true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 36).take 5 = ["אף", "אני", "אביא", "מצרי", "ומצרית"] ∧
     (words.drop 47).take 9 = ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "כרת"]) ∧
    (supports true false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSharedSeverityObjection
