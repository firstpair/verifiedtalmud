import VerifiedTalmud.Catalog
/-! 74b:7–8. Kind 1 is the beasts and kind 2 the leviathan. Outcome 1 is castrated, 2 cooled, 3 salted, 0 left alive for sport. Fish are unrestrained, so cooling would not stop them; salted fish is good, salted meat is not. -/
namespace Talmud.BeastsOfTheThousandHillsAndLeviathan
open Catalog

def paragraph7 : List String := ["ואף", "בהמות", "בהררי", "אלף", "זכר", "ונקבה", "בראם", "ואלמלי", "נזקקין", "זה", "לזה", "מחריבין", "כל", "העולם", "כולו", "מה", "עשה", "הקב\"ה", "סירס", "הזכר", "וצינן", "הנקבה", "ושמרה", "לצדיקים", "לעתיד", "לבא", "שנאמר", "(איוב", "מ,", "טז)", "הנה", "נא", "כחו", "במתניו", "זה", "זכר", "ואונו", "בשרירי", "בטנו", "זו", "נקבה"]
def paragraph8 : List String := ["התם", "נמי", "ליסרסיה", "לזכר", "וליצננה", "לנקבה", "דגים", "פריצי", "וליעביד", "איפכא", "איבעית", "אימא", "נקבה", "מליחא", "מעלי", "איבעית", "אימא", "כיון", "דכתיב", "(תהלים", "קד,", "כו)", "לויתן", "זה", "יצרת", "לשחק", "בו", "בהדי", "נקבה", "לאו", "אורח", "ארעא", "הכא", "נמי", "לימלחה", "לנקבה", "כוורא", "מליחא", "מעלי", "בשרא", "מליחא", "לא", "מעלי"]

def words : List String := paragraph7 ++ paragraph8
abbrev preserved (kind : Nat) (male : Bool) : Nat := if kind = 1 then (if male then 1 else 2) else (if male then 0 else 3)

theorem textualCase  :
    ((words.drop 18).take 6 = ["סירס", "הזכר", "וצינן", "הנקבה", "ושמרה", "לצדיקים"]) ∧
    (preserved 1 true = 1 ∧ preserved 1 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 5 = ["איבעית", "אימא", "נקבה", "מליחא", "מעלי"]) ∧
    (preserved 2 false = 3 ∧ preserved 2 true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeastsOfTheThousandHillsAndLeviathan
