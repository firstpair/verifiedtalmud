import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104a:6–7. Salt may be scattered on the altar ramp on Shabbat in the Temple, not in the country; yet straw may be spread in a rain-damaged courtyard. The first flag is the Temple; the second that the material becomes nullified in the ground. Straw is different, since it does not become nullified in the ground, and may be spread anywhere. -/
namespace Talmud.SaltOnTheRampAndStrawInTheYard
open Catalog

def paragraph6 : List String := ["גמ׳", "רמי", "ליה", "רב", "איקא", "מפשרוניא", "לרבא", "תנן", "בוזקין", "מלח", "על", "גבי", "הכבש", "בשביל", "שלא", "יחליקו", "במקדש", "אין", "במדינה", "לא", "ורמינהי", "חצר", "שנתקלקלה", "במימי", "גשמים", "מביא", "תבן", "ומרדה", "בה"]
def paragraph7 : List String := ["שאני", "תבן", "דלא", "מבטיל", "ליה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayScatter (inTemple nullifiedInGround : Bool) := inTemple || !nullifiedInGround

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-ika-of-pashronya» then decide ((paragraph6.drop 3).take 3 = ["רב", "איקא", "מפשרוניא"]) else
  false

theorem textualCase (t : Bool) :
    (participant «rav-ika-of-pashronya» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 16).take 4 = ["במקדש", "אין", "במדינה", "לא"]) ∧
    (mayScatter t true = t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (participant «rav-ika-of-pashronya» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 29).take 5 = ["שאני", "תבן", "דלא", "מבטיל", "ליה"]) ∧
    (mayScatter t false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SaltOnTheRampAndStrawInTheYard
