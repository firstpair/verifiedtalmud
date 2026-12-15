import VerifiedTalmud.Catalog
/-! 81a:9. Use the two glosses in order. Proud stands for the haughty bearing described in the aligned explanation. Allow dependence on ancestral merit and pride to vary independently. Hold the first fixed and compare opposite values of the second. -/
namespace Talmud.EzekielsTwoImagesInTheHomily
open Catalog

def words : List String := ["דרש", "רב", "אחא", "בר'", "חנינא", "מאי", "דכתיב", "(יחזקאל", "יח,", "ו)", "אל", "ההרים", "לא", "אכל", "שלא", "אכל", "בזכות", "אבותיו", "ועיניו", "לא", "נשא", "אל", "גלולי", "בית", "ישראל", "שלא", "הלך", "בקומה", "זקופה"]

abbrev reading (reliesOnAncestors proud : Bool) := (!reliesOnAncestors, !proud)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר'", "חנינא"]) else
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 10).take 8 = ["אל", "ההרים", "לא", "אכל", "שלא", "אכל", "בזכות", "אבותיו"] ∧
     (words.drop 18).take 11 = ["ועיניו", "לא", "נשא", "אל", "גלולי", "בית", "ישראל", "שלא", "הלך", "בקומה", "זקופה"]) ∧
    (reading a p = (true,true) ↔ a = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 14).take 4 = ["שלא", "אכל", "בזכות", "אבותיו"] ∧
     (words.drop 25).take 4 = ["שלא", "הלך", "בקומה", "זקופה"]) ∧
    ((reading a true).1 = (reading a false).1 ∧ (reading a true).2 ≠ (reading a false).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EzekielsTwoImagesInTheHomily
