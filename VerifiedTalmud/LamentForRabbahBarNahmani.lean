import VerifiedTalmud.Catalog
/-! 86a:10–11. Three days and three nights, and then seven days in all after the first note; the first number counts days, the second nights. Seven days in all, four beyond the first three. -/
namespace Talmud.LamentForRabbahBarNahmani
open Catalog

def paragraph10 : List String := ["ספדוהו", "תלתא", "יומי", "ותלתא", "לילותא", "נפל", "פתקא", "כל", "הפורש", "יהא", "בנידוי", "ספדוהו", "שבעה", "יומי", "נפל", "פתקא", "לכו", "לביתכם", "לשלום"]
def paragraph11 : List String := ["ההוא", "יומא", "דנח", "נפשיה", "דלייה", "זעפא", "ודרי", "לההוא", "טייעא", "כי", "רכיב", "גמלא", "מהאי", "גיסא", "דנהר", "פפא", "ושדייה", "בהך", "גיסא", "אמר", "מאי", "האי", "אמרי", "ליה", "נח", "נפשיה", "דרבה", "בר", "נחמני", "אמר", "לפניו", "רבונו", "של", "עולם", "כולי", "עלמא", "דידך", "הוא", "ורבה", "בר", "נחמני", "דידך", "את", "דרבה", "ורבה", "דידך", "אמאי", "קא", "מחרבת", "ליה", "לעלמא", "נח", "זעפא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mourningDays (first second : Nat) := first + second

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 45).take 3 = ["דרבה", "בר", "נחמני"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 5 = ["ספדוהו", "תלתא", "יומי", "ותלתא", "לילותא"]) ∧
    (mourningDays 3 3 = n → n = 6) := by
  refine ⟨by decide, ?_⟩
  unfold mourningDays
  omega

theorem consequence (first extra : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 3 = ["ספדוהו", "שבעה", "יומי"]) ∧
    (first = 3 → first + extra = 7 → extra = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LamentForRabbahBarNahmani
