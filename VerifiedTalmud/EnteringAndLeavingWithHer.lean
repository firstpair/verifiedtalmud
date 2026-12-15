import VerifiedTalmud.Catalog
/-! 39a:8–10. The flags mark that the property entered the husband’s domain and that it left it. Property that entered and then left the husband’s domain passes to the father’s. The flags mark a dispute over produce during her life and a dispute over the principal after her death. The mishna disputes the principal after death, where a dispute over produce in her lifetime would be expected. -/
namespace Talmud.EnteringAndLeavingWithHer
open Catalog

def paragraph8 : List String := ["אמר", "רב", "פפא", "דיוקא", "דמתניתין", "כוותיה", "דאביי", "ואע\"ג", "דקשיא", "מתה"]
def paragraph9 : List String := ["דקתני", "נכסים", "הנכנסים", "ויוצאים", "עמה", "מאי", "נכנסין", "ומאי", "יוצאין", "לאו", "נכנסין", "לרשות", "הבעל", "ויוצאים", "מרשות", "הבעל", "לרשות", "האב"]
def paragraph10 : List String := ["ואע\"ג", "דקשיא", "מתה", "אדמפלגי", "בגופה", "ולאחר", "מיתה", "לפלגו", "בחייה", "ולפירות"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev reachesFather (enteredHusband leftHusband : Bool) : Bool := enteredHusband && leftHusband
abbrev naturalDispute (fruitsInLife principalAfterDeath : Bool) : Bool := fruitsInLife || !principalAfterDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "דיוקא"]) else
  if p = «abaye» then decide ((words.drop 5).take 2 = ["כוותיה", "דאביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 8 = ["נכנסין", "לרשות", "הבעל", "ויוצאים", "מרשות", "הבעל", "לרשות", "האב"]) ∧
    (reachesFather true true = true ∧ reachesFather false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 7 = ["אדמפלגי", "בגופה", "ולאחר", "מיתה", "לפלגו", "בחייה", "ולפירות"]) ∧
    (naturalDispute true p = true ∧ naturalDispute false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EnteringAndLeavingWithHer
