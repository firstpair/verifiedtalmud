import VerifiedTalmud.Catalog
/-! 27b:14–15. The first reads three and the second two from this passage (then one from the next): five in all. The flags mark that one holds the reader repeats the middle verse and that the baraita has him repeat here. On that view he should repeat here too; the baraita does not, so it objects. Rav and Shmuel appear only in the English. -/
namespace Talmud.FiveVersePassageReadByTwo
open Catalog

def paragraph14 : List String := ["מיתיבי", "פרשה", "של", "ששה", "פסוקים", "קורין", "אותה", "בשנים", "ושל", "חמשה", "[ביחיד", "ואם]", "הראשון", "קורא", "ג'", "השני", "קורא", "שנים", "מפרשה", "זו", "ואחד", "מפרשה", "אחרת", "וי\"א", "ג'", "לפי", "שאין", "מתחילין", "בפרשה", "פחות", "משלשה", "פסוקין"]
def paragraph15 : List String := ["למ\"ד", "דולג", "לידלוג", "ולמאן", "דאמר", "פוסק", "ליפסוק", "שאני", "התם"]

def words : List String := paragraph14 ++ paragraph15
abbrev versesRead (first second : Nat) : Nat := first + second
abbrev baraitaObjects (holdsSkip skipsHere : Bool) : Bool := holdsSkip && !skipsHere

theorem textualCase (a b : Nat) :
    ((words.drop 12).take 8 = ["הראשון", "קורא", "ג'", "השני", "קורא", "שנים", "מפרשה", "זו"]) ∧
    (a = 3 → b = 2 → versesRead a b = 5) := by
  refine ⟨by decide, ?_⟩
  unfold versesRead
  omega

theorem consequence (h s : Bool) :
    ((words.drop 32).take 3 = ["למ\"ד", "דולג", "לידלוג"]) ∧
    (baraitaObjects h s = true ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.FiveVersePassageReadByTwo
