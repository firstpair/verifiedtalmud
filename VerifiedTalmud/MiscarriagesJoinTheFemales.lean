import VerifiedTalmud.Catalog
/-! 119a:9–10. The numbers count pregnancies and miscarriages. Half of the births are female, and the miscarriages join them, so males are at most half of all pregnancies. The first flag marks that she is presumed free to marry anyone, the second Rabbi Meir’s concern for a minority. Since she is presumed free, he is not concerned. -/
namespace Talmud.MiscarriagesJoinTheFemales
open Catalog

def paragraph9 : List String := ["במאי", "אוקימתא", "כר'", "מאיר", "אימא", "סיפא", "היתה", "לה", "חמות", "אינה", "חוששת", "אמאי", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "מתעברות", "ויולדות", "מיעוט", "מפילות", "וכל", "היולדות", "מחצה", "זכרים", "ומחצה", "נקבות", "סמוך", "מיעוטא", "דמפילות", "למחצה", "נקבות", "והוו", "ליה", "זכרים", "מיעוטא", "וליחוש"]
def paragraph10 : List String := ["דלמא", "כיון", "דאיחזקה", "לשוק", "לא", "חייש", "רישא", "דאיחזק", "לייבום", "תייבם"]

def words : List String := paragraph9 ++ paragraph10
abbrev maleShare (pregnant miscarried : Nat) : Nat := (pregnant - miscarried) / 2
abbrev concerned (presumedFree minorityMatters : Bool) : Bool := !presumedFree && minorityMatters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["כר'", "מאיר"]) else
  false

theorem textualCase (p m : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 9 = ["סמוך", "מיעוטא", "דמפילות", "למחצה", "נקבות", "והוו", "ליה", "זכרים", "מיעוטא"]) ∧
    (2 * maleShare p m ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold maleShare
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 39).take 5 = ["כיון", "דאיחזקה", "לשוק", "לא", "חייש"]) ∧
    (concerned true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MiscarriagesJoinTheFemales
