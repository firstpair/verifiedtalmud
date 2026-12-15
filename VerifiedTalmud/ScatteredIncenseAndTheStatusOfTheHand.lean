import VerifiedTalmud.Catalog
/-! 48a:8. True selects the service vessel analogy and false the animal’s neck. Hold scattering from the handfuls fixed. Rav Pappa’s question remains unresolved. Show only that the candidate answers differ. -/
namespace Talmud.ScatteredIncenseAndTheStatusOfTheHand
open Catalog

def words : List String := ["בעי", "רב", "פפא", "נתפזר", "הקטורת", "ממלוא", "חפניו", "מהו", "ידו", "כצואר", "בהמה", "דמי", "ופסולה", "או", "דילמא", "ככלי", "שרת", "דמי", "ולא", "פסולה", "תיקו"]

abbrev rejected (vessel : Bool) := !vessel

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["בעי", "רב", "פפא", "נתפזר", "הקטורת", "ממלוא", "חפניו", "מהו"] ∧
     (words.drop 8).take 5 = ["ידו", "כצואר", "בהמה", "דמי", "ופסולה"] ∧
     (words.drop 15).take 5 = ["ככלי", "שרת", "דמי", "ולא", "פסולה"]) ∧
    (rejected v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 8 = ["או", "דילמא", "ככלי", "שרת", "דמי", "ולא", "פסולה", "תיקו"]) ∧
    (¬ ∃ answer : Bool, rejected true = answer ∧ rejected false = answer) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScatteredIncenseAndTheStatusOfTheHand
