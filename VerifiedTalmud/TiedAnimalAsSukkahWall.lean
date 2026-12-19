import VerifiedTalmud.Catalog
/-! 23a:9–10. The flag says which decree; concern. Uncommon. -/
namespace Talmud.TiedAnimalAsSukkahWall
open Catalog

def paragraph9 : List String := ["למאן", "דאמר", "גזרה", "שמא", "תמות", "ניחוש", "שמא", "תברח", "אלא", "בפיל", "שאינו", "קשור", "כולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בבהמה", "קשורה", "למ\"ד", "גזרה", "שמא", "תמות", "חיישינן", "למ\"ד", "גזרה", "שמא", "תברח", "לא", "חיישינן"]
def paragraph10 : List String := ["ולמאן", "דאמר", "גזרה", "שמא", "תברח", "ניחוש", "שמא", "תמות", "מיתה", "לא", "שכיחא", "והאיכא", "רווחא", "דביני", "ביני", "דעביד", "ליה", "בהוצא", "ודפנא"]

def words : List String := paragraph9 ++ paragraph10
abbrev concern4867 (dieDecree : Bool) : Bool := dieDecree

theorem textualCase  :
    ((words.drop 20).take 5 = ["למ\"ד", "גזרה", "שמא", "תמות", "חיישינן"]) ∧
    (concern4867 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 3 = ["מיתה", "לא", "שכיחא"]) ∧
    (concern4867 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiedAnimalAsSukkahWall
