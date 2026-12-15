import VerifiedTalmud.Catalog
/-! 57b:10–12. Strip conjunctions and compare the Hebrew headwords before applying the clarification about relieving oneself. Count the shared usage once. This is a lexical comparison of the lists. -/
namespace Talmud.SharedTermInTheThreeLists
open Catalog

def paragraph10 : List String := ["ג'", "נכנסין", "לגוף", "ואין", "הגוף", "נהנה", "מהן", "גודגדניות", "וכפניות", "ופגי", "תמרה", "שלשה", "אין", "נכנסין", "לגוף", "והגוף", "נהנה", "מהן", "אלו", "הן", "רחיצה", "וסיכה", "ותשמיש", "שלשה", "מעין", "העולם", "הבא", "אלו", "הן", "שבת", "שמש", "ותשמיש"]
def paragraph11 : List String := ["תשמיש", "דמאי", "אילימא", "תשמיש", "המטה", "הא", "מכחש", "כחיש", "אלא", "תשמיש", "נקבים"]
def paragraph12 : List String := ["שלשה", "משיבין", "דעתו", "של", "אדם", "אלו", "הן", "קול", "ומראה", "וריח", "שלשה", "מרחיבין", "דעתו", "של", "אדם", "אלו", "הן", "דירה", "נאה", "ואשה", "נאה", "וכלים", "נאים:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev bodily : List String := ["רחיצה", "סיכה", "תשמיש"]
abbrev foretastes : List String := ["שבת", "שמש", "תשמיש"]
abbrev restorative : List String := ["קול", "מראה", "ריח"]

theorem textualCase  :
    ((words.drop 20).take 3 = ["רחיצה", "וסיכה", "ותשמיש"] ∧
     (words.drop 29).take 3 = ["שבת", "שמש", "ותשמיש"] ∧
     (words.drop 40).take 3 = ["אלא", "תשמיש", "נקבים"]) ∧
    (bodily.filter (fun x => foretastes.contains x) = ["תשמיש"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 10 = ["שלשה", "משיבין", "דעתו", "של", "אדם", "אלו", "הן", "קול", "ומראה", "וריח"]) ∧
    ((bodily ++ foretastes ++ restorative).eraseDups.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharedTermInTheThreeLists
