import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:4–5. Though each is stoned as an individual, the tribe is tried by the court of the multitude, the Great Sanhedrin of seventy-one. The model takes the size of the lesser court at the gates as a parameter. The flags mark an individual and a whole tribe. “That man or that woman” goes to your gates, a lesser court; a whole city, and so a whole tribe, does not. -/
namespace Talmud.TribeJudgedBySeventyOne
open Catalog

def paragraph4 : List String := ["רבינא", "אמר", "לעולם", "בשבט", "שהודח", "ודקא", "קשיא", "לך", "בדינא", "דרבים", "דיינינן", "ליה", "אין", "אע\"ג", "דקטלינן", "ביחיד", "בי", "דינא", "דרבים", "דיינינן", "ליה"]
def paragraph5 : List String := ["מי", "לא", "א\"ר", "חמא", "בר'", "יוסי", "א\"ר", "אושעיא", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "או", "את", "האשה", "ההיא", "וגו'", "איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "העיר", "כולה", "לשעריך", "הכא", "נמי", "איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "השבט", "כולו", "לשעריך:"]

def words : List String := paragraph4 ++ paragraph5
abbrev courtSize (wholeTribe : Bool) (gates : Nat) : Nat := if wholeTribe then 71 else gates
abbrev toGates (individual wholeTribe : Bool) := individual && !wholeTribe

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rabbi-hama-b-yosei» then decide ((words.drop 24).take 3 = ["חמא", "בר'", "יוסי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 28).take 1 = ["אושעיא"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-hama-b-yosei» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 8).take 4 = ["בדינא", "דרבים", "דיינינן", "ליה"]) ∧
    (courtSize true g = 71 ∧ courtSize false g = g) := by
  refine ⟨by decide, ?_⟩
  simp [courtSize]

theorem consequence (i : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-hama-b-yosei» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 60).take 6 = ["ואי", "אתה", "מוציא", "כל", "השבט", "כולו"]) ∧
    (toGates true false = true ∧ toGates i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TribeJudgedBySeventyOne
