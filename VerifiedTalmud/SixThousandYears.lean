import VerifiedTalmud.Catalog
/-! 9a:5–6. Six thousand. When. -/
namespace Talmud.SixThousandYears
open Catalog

def paragraph5 : List String := ["תנא", "דבי", "אליהו", "ששת", "אלפים", "שנה", "הוי", "העולם", "שני", "אלפים", "תוהו", "שני", "אלפים", "תורה", "שני", "אלפים", "ימות", "המשיח", "בעונותינו", "שרבו", "יצאו", "מהן", "מה", "שיצאו", "מהן"]
def paragraph6 : List String := ["שני", "אלפים", "תורה", "מאימת", "אי", "נימא", "ממתן", "תורה", "עד", "השתא", "ליכא", "כולי", "האי", "דכי", "מעיינת", "בהו", "תרי", "אלפי", "פרטי", "דהאי", "אלפא", "הוא", "דהואי"]

def words : List String := paragraph5 ++ paragraph6
abbrev years5592 : Nat := 6000

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 2).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 3).take 5 = ["ששת", "אלפים", "שנה", "הוי", "העולם"]) ∧
    (years5592 = 6000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     (words.drop 25).take 4 = ["שני", "אלפים", "תורה", "מאימת"]) ∧
    (years5592 = 6000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixThousandYears
