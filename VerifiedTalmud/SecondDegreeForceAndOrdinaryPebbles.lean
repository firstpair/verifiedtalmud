import VerifiedTalmud.Catalog
/-! 19a:6–9. Measure liability in halves of the loss. Compare confining half payment to second-degree force with full payment for both. Rav Ashi’s question remains open. Compare ordinary pebble damage with pebbles propelled by kicking, keeping this question separate from second-degree force. -/
namespace Talmud.SecondDegreeForceAndOrdinaryPebbles
open Catalog

def paragraph6 : List String := ["בעי", "רב", "אשי", "כח", "כחו", "לסומכוס", "ככחו", "דמי", "או", "לא"]
def paragraph7 : List String := ["מי", "גמיר", "הלכה", "ומוקי", "לה", "בכח", "כחו", "או", "דלמא", "לא", "גמיר", "הלכה", "כלל", "תיקו"]
def paragraph8 : List String := ["היתה", "מבעטת", "או", "שהיו", "צרורות", "מנתזין", "מתחת", "רגליה", "ושברה", "את", "הכלים", "משלם", "חצי", "נזק", "איבעיא", "להו", "היכי", "קאמר"]
def paragraph9 : List String := ["היתה", "מבעטת", "והזיקה", "בביעוטה", "או", "צרורות", "כאורחייהו", "משלם", "חצי", "נזק", "ורבנן", "היא", "או", "דלמא", "היתה", "מבעטת", "והזיקה", "בביעוטה", "או", "צרורות", "מחמת", "ביעוט", "משלם", "חצי", "נזק", "הא", "כי", "אורחיה", "משלם", "נזק", "שלם", "ומני", "סומכוס", "היא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev halves (tradition indirect : Bool) : Nat := if tradition && indirect then 1 else 2
abbrev mishnah (sumakhos kicking : Bool) : Nat := if sumakhos && !kicking then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["בעי", "רב", "אשי"]) else
  if p = «sumkhos» then decide ((words.drop 5).take 1 = ["לסומכוס"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 3).take 7 = ["כח", "כחו", "לסומכוס", "ככחו", "דמי", "או", "לא"] ∧
     (words.drop 10).take 7 = ["מי", "גמיר", "הלכה", "ומוקי", "לה", "בכח", "כחו"] ∧
     (words.drop 17).take 7 = ["או", "דלמא", "לא", "גמיר", "הלכה", "כלל", "תיקו"]) ∧
    (halves true i ≠ halves false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 47).take 7 = ["צרורות", "כאורחייהו", "משלם", "חצי", "נזק", "ורבנן", "היא"] ∧
     (words.drop 61).take 6 = ["צרורות", "מחמת", "ביעוט", "משלם", "חצי", "נזק"] ∧
     (words.drop 67).take 6 = ["הא", "כי", "אורחיה", "משלם", "נזק", "שלם"]) ∧
    (mishnah true k ≠ mishnah false k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SecondDegreeForceAndOrdinaryPebbles
