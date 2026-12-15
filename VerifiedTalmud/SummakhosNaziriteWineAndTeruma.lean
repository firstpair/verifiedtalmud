import VerifiedTalmud.Catalog
/-! 30b:7–8. First flag: the person is a nazirite; second: he can ask a Sage to annul his vow. Since annulment is possible, wine is fit for him. First flag: the teruma designation is annulled; second: the produce then reverts to untithed status. Annulled teruma becomes tevel again, which is forbidden, so it remains unusable. -/
namespace Talmud.SummakhosNaziriteWineAndTeruma
open Catalog

def paragraph7 : List String := ["סומכוס", "אומר", "בחולין:", "ואילו", "לנזיר", "ביין", "לא", "פליג", "מאי", "טעמא", "אפשר", "דמתשיל", "אנזירותיה"]
def paragraph8 : List String := ["אי", "הכי", "תרומה", "נמי", "אפשר", "דמיתשיל", "עילויה", "אי", "מתשיל", "עלה", "הדרא", "לטיבלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev eiruvWine (nazir canAnnul : Bool) : Bool := !nazir || canAnnul
abbrev usableTeruma (annulled tevelAgain : Bool) : Bool := annulled && !tevelAgain

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 0).take 1 = ["סומכוס"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 10).take 3 = ["אפשר", "דמתשיל", "אנזירותיה"]) ∧
    (eiruvWine true true = true ∧ eiruvWine false c = true ∧ eiruvWine true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 20).take 5 = ["אי", "מתשיל", "עלה", "הדרא", "לטיבלא"]) ∧
    (usableTeruma true true = false ∧ usableTeruma false t = false ∧ usableTeruma true false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SummakhosNaziriteWineAndTeruma
