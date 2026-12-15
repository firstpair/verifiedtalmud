import VerifiedTalmud.Catalog
/-! 95b:6–7. The one who says he accepts reads Rav Zevid’s baraita: all good wine is owed only because he said “for cooking”, so otherwise he accepts; the flags mark saying “for cooking” and that reading. Rav Aḥa and Ravina, who dispute this, are not named because the catalog entries for them are ambiguous. Rav Zevid’s; anyone the model marks as the source is he. -/
namespace Talmud.RavZevidAndTheWineCellar
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "מרתף", "של", "יין", "ולא", "א\"ל", "למקפה", "מאי", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "מקבל", "וחד", "אמר", "לא", "מקבל"]
def paragraph7 : List String := ["מאן", "דאמר", "מקבל", "דייק", "מדרב", "זביד", "דקתני", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "ואוקימנא", "דאמר", "ליה", "למקפה", "טעמא", "דאמר", "ליה", "למקפה", "הא", "לא", "א\"ל", "למקפה", "מקבל"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustAccept (saidForCooking zevidReading : Bool) : Bool := zevidReading && !saidForCooking
abbrev source (p : Person) : Bool := decide (p = «rav-zevid»)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 25).take 2 = ["מדרב", "זביד"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 34).take 5 = ["נותן", "לו", "יין", "שכולו", "יפה"]) ∧
    (mustAccept false true = true ∧ mustAccept true z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 25).take 2 = ["מדרב", "זביד"]) ∧
    (∀ p : Person, source p = true → p = «rav-zevid») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavZevidAndTheWineCellar
