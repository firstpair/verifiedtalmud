import VerifiedTalmud.Catalog
/-! 50b:3. Classify only the three combinations discussed by Rav Pappa. A private offering outside has an exceptional precedent. -/
namespace Talmud.AltarIncensePrecedent
open Catalog

def words : List String := ["אמר", "רב", "פפא", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "ציבור", "על", "מזבח", "החיצון", "דלא", "אשכחן", "ולא", "מיבעיא", "יחיד", "על", "מזבח", "הפנימי", "דלא", "אשכחן", "אלא", "אפילו", "יחיד", "על", "מזבח", "החיצון", "דאשכחן", "בנשיאים", "הוראת", "שעה", "היתה:"]

def named (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false
def exceptional (privateDonor outside : Bool) := privateDonor && outside
def noExample (privateDonor outside : Bool) := privateDonor != outside

theorem partition (i o : Bool) :
    named «rav-pappa» = true ∧
    (words.drop 8).take 4 = ["ציבור", "על", "מזבח", "החיצון"] ∧
    (words.drop 16).take 4 = ["יחיד", "על", "מזבח", "הפנימי"] ∧
    (noExample i o = true ∨ exceptional i o = true ↔ i = true ∨ o = true) := by
  cases i <;> cases o <;> decide

theorem precedent (i o : Bool) :
    named «rav-pappa» = true ∧
    (words.drop 24).take 9 = ["יחיד", "על", "מזבח", "החיצון", "דאשכחן", "בנשיאים", "הוראת", "שעה", "היתה:"] ∧
    (exceptional i o = true → noExample i o = false) := by
  cases i <;> cases o <;> decide

end Talmud.AltarIncensePrecedent
