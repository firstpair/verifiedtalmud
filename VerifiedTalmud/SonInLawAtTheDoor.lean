import VerifiedTalmud.Catalog
/-! 12b:8–9. The flags mark dwelling in the father-in-law’s house, passing its door, and a special ground for suspicion. The mother-in-law was already suspected with him. -/
namespace Talmud.SonInLawAtTheDoor
open Catalog

def paragraph8 : List String := ["ועל", "דמבטיל", "גיטא", "ועל", "דמסר", "מודעא", "אגיטא", "ועל", "דמצער", "שלוחא", "דרבנן", "ועל", "דחלה", "שמתא", "עילויה", "תלתין", "יומין"]
def paragraph9 : List String := ["ועל", "חתנא", "דדייר", "בי", "חמוה", "דדייר", "אין", "חליף", "לא", "והא", "ההוא", "חתנא", "דחליף", "אבבא", "דבי", "חמוה", "ונגדיה", "רב", "ששת", "ההוא", "מידם", "הות", "דיימא", "חמתיה", "מיניה"]

def words : List String := paragraph8 ++ paragraph9
abbrev flogged (dwells passes strict : Bool) := dwells || (passes && strict)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 35).take 1 = ["ששת"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 5 = ["ועל", "חתנא", "דדייר", "בי", "חמוה"] ∧
     (words.drop 22).take 4 = ["דדייר", "אין", "חליף", "לא"]) ∧
    (flogged false p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 33).take 3 = ["ונגדיה", "רב", "ששת"] ∧
     (words.drop 37).take 5 = ["מידם", "הות", "דיימא", "חמתיה", "מיניה"]) ∧
    (flogged false true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SonInLawAtTheDoor
