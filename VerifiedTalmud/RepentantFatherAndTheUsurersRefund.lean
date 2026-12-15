import VerifiedTalmud.Catalog
/-! 94b:10–13. First flag: the father repented; second: he died before he could return the money. Following Rav Pineḥas, the father is honoured only as one who repented, and a repentant man still holding interest is one who died before returning it. First flag: the usurer offers the money back; second: the enactment that such refunds are not accepted. The emended baraita (94b:12) says they return it and it is not accepted; 94b:13 explains they offer it to fulfil their duty to Heaven. -/
namespace Talmud.RepentantFatherAndTheUsurersRefund
open Catalog

def paragraph10 : List String := ["כדאמר", "רב", "פנחס", "בשעשה", "תשובה", "הכא", "נמי", "בשעשה", "תשובה", "אי", "עשה", "תשובה", "מאי", "בעי", "גביה", "איבעי", "ליה", "לאהדורי", "שלא", "הספיק", "להחזיר", "עד", "שמת"]
def paragraph11 : List String := ["תא", "שמע", "הגזלנים", "ומלוי", "ברבית", "אע\"פ", "שגבו", "מחזירין"]
def paragraph12 : List String := ["גזלנין", "מאי", "שגבו", "איכא", "אי", "גזול", "גזול", "ואי", "לא", "גזול", "לא", "גזול", "אלא", "אימא", "הגזלנין", "ומאי", "ניהו", "מלוי", "רביות", "אע\"פ", "שגבו", "מחזירין", "אמרי", "מחזירין", "ואין", "מקבלין", "מהם"]
def paragraph13 : List String := ["אלא", "למה", "מחזירין", "לצאת", "ידי", "שמים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev heirsReturn (fatherRepented diedBeforeReturning : Bool) : Bool := fatherRepented && diedBeforeReturning
abbrev refundAccepted (offered enactment : Bool) : Bool := offered && !enactment

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((words.drop 1).take 2 = ["רב", "פנחס"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pinehas» = true ∧
     (words.drop 3).take 2 = ["בשעשה", "תשובה"]) ∧
    (heirsReturn true true = true ∧ heirsReturn false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-pinehas» = true ∧
     (words.drop 54).take 4 = ["מחזירין", "ואין", "מקבלין", "מהם"]) ∧
    (refundAccepted true true = false ∧ refundAccepted true false = true ∧ refundAccepted false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RepentantFatherAndTheUsurersRefund
