import VerifiedTalmud.Catalog
/-! 39b:3. Testimony. Disclosure. -/
namespace Talmud.TestimonyOrDisclosure
open Catalog

def words : List String := ["אי", "בעית", "אימא", "דכ\"ע", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "והכא", "בהא", "קמיפלגי", "מ\"ד", "בפני", "ב'", "סבר", "סהדותא", "בעינן", "ומאן", "דאמר", "בפני", "ג'", "קסבר", "גלויי", "מילתא", "בעינן"]

abbrev needed3396 (testimony : Bool) : Nat := if testimony then 2 else 3

theorem textualCase  :
    ((words.drop 12).take 6 = ["מ\"ד", "בפני", "ב'", "סבר", "סהדותא", "בעינן"]) ∧
    (needed3396 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["ומאן", "דאמר", "בפני", "ג'", "קסבר", "גלויי", "מילתא", "בעינן"]) ∧
    (needed3396 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestimonyOrDisclosure
