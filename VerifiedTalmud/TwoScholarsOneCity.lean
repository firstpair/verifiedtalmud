import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:4. The flag records that the two scholars of one city are agreeable to each other in legal discussion. Count the scholars who die and those who are exiled, with one death as stated. -/
namespace Talmud.TwoScholarsOneCity
open Catalog

def words : List String := ["וא\"ר", "אילעא", "בר", "יברכיה", "שני", "ת\"ח", "הדרין", "בעיר", "אחת", "ואין", "נוחין", "זה", "לזה", "בהלכה", "אחד", "מת", "ואחד", "גולה", "שנאמר", "(דברים", "ד,", "מב)", "לנוס", "שמה", "רוצח", "אשר", "ירצח", "את", "רעהו", "בבלי", "דעת", "ואין", "דעת", "אלא", "תורה", "שנאמר", "(הושע", "ד,", "ו)", "נדמו", "עמי", "מבלי", "הדעת"]

abbrev fate (agreeable : Bool) := !agreeable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-b-yeverekhya» then decide ((words.drop 1).take 3 = ["אילעא", "בר", "יברכיה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-ila-b-yeverekhya» = true ∧
     (words.drop 6).take 8 = ["הדרין", "בעיר", "אחת", "ואין", "נוחין", "זה", "לזה", "בהלכה"]) ∧
    (fate a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d e : Nat) :
    (inPassage «rabbi-ila-b-yeverekhya» = true ∧
     (words.drop 14).take 4 = ["אחד", "מת", "ואחד", "גולה"]) ∧
    (d + e = 2 → d = 1 → e = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoScholarsOneCity
