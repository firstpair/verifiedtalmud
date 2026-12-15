import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:16–17. The flags mark that the animal died from ordinary work and that the borrower was negligent. He can say “I did not borrow it to stand in a canopy”, so death from work does not make him liable; only negligence outside ordinary work would. The flags mark that the animal was weakened by work and that it died from work. Rava exempts the borrower in either case. -/
namespace Talmud.BorrowedNotToStandInACanopy
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "ההוא", "מרבנן", "ורב", "חלקיה", "בריה", "דרב", "אויא", "שמיה", "מכלל", "דכי", "מתה", "מחמת", "מלאכה", "מחייב", "נימא", "לאו", "לאוקמא", "בכילתא", "שאילתה"]
def paragraph17 : List String := ["אלא", "אמר", "רבא", "לא", "מיבעיא", "כחש", "בשר", "מחמת", "מלאכה", "דפטור", "אלא", "אפי'", "מתה", "מחמת", "מלאכה", "נמי", "פטור", "דאמר", "ליה", "לאו", "לאוקמא", "בכילתא", "שאילתה"]

def words : List String := paragraph16 ++ paragraph17
abbrev borrowerLiable (diedFromWork negligent : Bool) : Bool := !diedFromWork && negligent
abbrev exemptForWork (weakened died : Bool) : Bool := weakened || died

def inPassage (p : Person) : Bool :=
  if p = «rav-hilkiya-son-of-rav-avya» then decide ((words.drop 5).take 4 = ["חלקיה", "בריה", "דרב", "אויא"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["רבא"]) else
  false

theorem textualCase (d n : Bool) :
    (inPassage «rav-hilkiya-son-of-rav-avya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["לאו", "לאוקמא", "בכילתא", "שאילתה"]) ∧
    (borrowerLiable d n = true ↔ d = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rav-hilkiya-son-of-rav-avya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 6 = ["אפי'", "מתה", "מחמת", "מלאכה", "נמי", "פטור"]) ∧
    (exemptForWork w d = false ↔ w = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.BorrowedNotToStandInACanopy
