import VerifiedTalmud.Catalog
/-! 16b:8–9. Not piggul (“it shall not be accepted”) and not notar (“it shall not be credited”); only impurity. The flags mark the three disqualifications. Rav Pappa: no; it speaks of the impurity of handfuls of flour. The flag-free fact: impurity is atoned only without piggul. -/
namespace Talmud.FrontplateAndTheImpurityOfHandfuls
open Catalog

def paragraph8 : List String := ["וכי", "איזה", "עון", "הוא", "נושא", "אם", "עון", "פיגול", "הרי", "כבר", "נאמר", "(ויקרא", "יט,", "ז)", "לא", "ירצה", "אם", "עון", "נותר", "הרי", "כבר", "נאמר", "(ויקרא", "ז,", "יח)", "לא", "יחשב"]
def paragraph9 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בציבור", "מאי", "לאו", "טומאת", "דם", "אמר", "רב", "פפא", "לא", "טומאת", "קמצים"]

def words : List String := paragraph8 ++ paragraph9
abbrev bornByPlate (piggul notar impurity : Bool) := !piggul && !notar && impurity

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 40).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p n i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["אם", "עון", "פיגול", "הרי", "כבר", "נאמר"]) ∧
    (bornByPlate p n i = true ↔ p = false ∧ n = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> cases i <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 43).take 3 = ["לא", "טומאת", "קמצים"]) ∧
    (bornByPlate true false true = false ∧ bornByPlate false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrontplateAndTheImpurityOfHandfuls
