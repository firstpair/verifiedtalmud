import VerifiedTalmud.Catalog
/-! 90a:8–12. Either the voluntary offering or the sinner’s offering could supply the wheat side. The first field records that shared feature. The sinner’s offering atones and the voluntary offering requires oil and frankincense. Exactly one additional reason fits each proposed reading. -/
namespace Talmud.TwoReasonsForWheatToPrecedeBarley
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "מנחת", "סוטה", "ומנחת", "נדבה", "איזו", "מהן", "קודמת", "מנחת", "נדבה", "קדמה", "שכן", "טעונה", "שמן", "(או)", "ולבונה", "או", "דלמא", "מנחת", "סוטה", "קדמה", "שכן", "באה", "לברר", "עון"]
def paragraph9 : List String := ["ת\"ש", "מנחת", "חוטא", "קודמת", "למנחת", "נדבה", "מנחת", "חוטא", "הוא", "דקדמה", "למנחת", "נדבה", "הא", "מנחת", "סוטה", "לא", "מי", "קתני", "מפני", "שהיא", "מכפרת", "מפני", "שהיא", "באה", "על", "חטא", "קתני", "והא", "נמי", "באה", "על", "חטא"]
def paragraph10 : List String := ["ת\"ש", "זו", "קודמת", "לזו", "שזו", "באה", "מן", "החיטין", "וזו", "באה", "מן", "השעורין", "מאי", "לאו", "מנחת", "נדבה", "למנחת", "סוטה", "לא", "מנחת", "חוטא", "למנחת", "סוטה"]
def paragraph11 : List String := ["תיפוק", "לי", "דהא", "מכפרת", "והא", "לא", "מכפרת"]
def paragraph12 : List String := ["ואלא", "מאי", "מנחת", "נדבה", "תיפוק", "לי", "דזו", "טעונה", "שמן", "ולבונה", "וזו", "אינה", "טעונה", "שמן", "ולבונה", "אלא", "חד", "מתרי", "טעמי", "[נקיט]:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev reasons316 (voluntary : Bool) := (true, !voluntary, voluntary)

theorem textualCase (v : Bool) :
    ((words.drop 2).take 7 = ["מנחת", "סוטה", "ומנחת", "נדבה", "איזו", "מהן", "קודמת"] ∧
     (words.drop 77).take 4 = ["מנחת", "חוטא", "למנחת", "סוטה"]) ∧
    ((reasons316 v).1 = (reasons316 (!v)).1) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    ((words.drop 83).take 5 = ["דהא", "מכפרת", "והא", "לא", "מכפרת"] ∧
     (words.drop 94).take 9 = ["דזו", "טעונה", "שמן", "ולבונה", "וזו", "אינה", "טעונה", "שמן", "ולבונה"] ∧
     (words.drop 104).take 4 = ["חד", "מתרי", "טעמי", "[נקיט]:"]) ∧
    ((reasons316 v).2.1 ≠ (reasons316 v).2.2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoReasonsForWheatToPrecedeBarley
