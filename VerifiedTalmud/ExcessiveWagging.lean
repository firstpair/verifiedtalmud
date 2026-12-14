import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:5–6. A true flag marks the animal’s usual manner of wagging, about which no question arises. The first flag makes intent to damage a requirement of the category. The case has no such intent. The question is left unresolved in the text. -/
namespace Talmud.ExcessiveWagging
open Catalog

def paragraph5 : List String := ["וכי", "מאחר", "דאורחיה", "מאי", "מבעיא", "ליה", "כשכוש", "יתירא", "מבעיא", "ליה"]
def paragraph6 : List String := ["בעי", "רב", "עינא", "כשכשה", "באמתה", "מהו", "מי", "אמרינן", "מידי", "דהוה", "אקרן", "קרן", "לאו", "יצרא", "קתקיף", "ליה", "הכא", "נמי", "לא", "שנא", "או", "דלמא", "קרן", "כוונתו", "להזיק", "הא", "אין", "כוונתה", "להזיק", "תיקו"]

def words : List String := paragraph5 ++ paragraph6
abbrev inQuestion (usual : Bool) := !usual
abbrev sameAsHorn (needsIntent hasIntent : Bool) := !needsIntent || hasIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-eina» then decide ((words.drop 12).take 1 = ["עינא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-eina» = true ∧
     (words.drop 6).take 4 = ["כשכוש", "יתירא", "מבעיא", "ליה"]) ∧
    (inQuestion u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-eina» = true ∧
     (words.drop 32).take 8 = ["קרן", "כוונתו", "להזיק", "הא", "אין", "כוונתה", "להזיק", "תיקו"]) ∧
    (sameAsHorn n false = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ExcessiveWagging
