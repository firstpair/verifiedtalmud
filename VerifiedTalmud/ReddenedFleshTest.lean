import VerifiedTalmud.Catalog
/-! 53b:15. The flags record the location over the intestines and reddening of the flesh. Rav Zevid’s version adds a separate test for the organs of slaughter, which is not modeled. -/
namespace Talmud.ReddenedFleshTest
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "בקוץ", "עד", "שתינקב", "לחלל", "בדרוסה", "משיאדים", "בשר", "כנגד", "בני", "מעיים", "רב", "זביד", "מתני", "הכי", "בדרוסה", "משיאדים", "בשר", "כנגד", "בני", "מעיים", "בסימנים", "עד", "שיאדימו", "סימנים", "עצמם"]

abbrev affected (overIntestines reddened : Bool) := overIntestines && reddened

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-zevid» then decide ((words.drop 14).take 1 = ["זביד"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 7).take 6 = ["בדרוסה", "משיאדים", "בשר", "כנגד", "בני", "מעיים"]) ∧
    (affected true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 23).take 5 = ["בסימנים", "עד", "שיאדימו", "סימנים", "עצמם"]) ∧
    (affected o r = true ↔ o = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.ReddenedFleshTest
