import VerifiedTalmud.Catalog
/-! 53a:13–15. Compare who died under the stated condition about future remarriage. Reversing the death changes the modeled result only if the condition is met. Under the conditional formulation, failure of the remarriage condition suffices to erase the distinction. Collection, by contrast, identifies both facts. -/
namespace Talmud.LakishAndTheDirectionOfTheMarriageClaim
open Catalog

def paragraph13 : List String := ["יתיב", "ר\"נ", "ועולא", "ואבימי", "בר", "רב", "פפי", "ויתיב", "רב", "חייא", "בר", "אמי", "גבייהו", "אתא", "ההוא", "גברא", "דשכיבא", "ארוסתו", "אמרי", "ליה", "זיל", "קבר", "או", "הב", "לה", "כתובתה", "אמר", "להו", "רב", "חייא", "תנינא", "אשתו", "ארוסה", "לא", "אונן", "ולא", "מיטמא", "לה", "וכן", "היא", "לא", "אוננת", "ולא", "מיטמאה", "לו", "מתה", "אינו", "יורשה", "מת", "הוא", "גובה", "כתובתה"]
def paragraph14 : List String := ["טעמא", "דמת", "הוא", "הא", "מתה", "היא", "אין", "לה", "כתובה", "מאי", "טעמא", "אמר", "רב", "הושעיא", "שאין", "אני", "קורא", "בה", "לכשתנשאי", "לאחר", "תטלי", "מה", "שכתוב", "ליכי"]
def paragraph15 : List String := ["כי", "אתא", "רבין", "אמר", "ריש", "לקיש", "ארוסה", "שמתה", "אין", "לה", "כתובה", "אמר", "להו", "אביי", "זילו", "אמרי", "ליה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
def collects (husbandDied canRemarry : Bool) := husbandDied && canRemarry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 80).take 2 = ["ריש", "לקיש"]) else
  if p = «abaye» then decide ((words.drop 89).take 1 = ["אביי"]) else
  if p = «ravin» then decide ((words.drop 78).take 1 = ["רבין"]) else
  if p = «rav-hoshaya» then decide ((words.drop 64).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 48).take 4 = ["מת", "הוא", "גובה", "כתובתה"] ∧
     (words.drop 56).take 5 = ["מתה", "היא", "אין", "לה", "כתובה"] ∧
     (words.drop 70).take 2 = ["לכשתנשאי", "לאחר"]) ∧
    (collects true r ≠ collects false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 82).take 5 = ["ארוסה", "שמתה", "אין", "לה", "כתובה"] ∧
     (words.drop 45).take 3 = ["מתה", "אינו", "יורשה"]) ∧
    ((collects h r = true ↔ h = true ∧ r = true) ∧ collects h false = collects (!h) false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.LakishAndTheDirectionOfTheMarriageClaim
