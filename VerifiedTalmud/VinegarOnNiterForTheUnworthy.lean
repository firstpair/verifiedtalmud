import VerifiedTalmud.Catalog
/-! 133a:14. Abaye asks for the plain sense of the verse about vinegar on niter. The first flag marks teaching and the second a worthy student; the verse speaks of a teacher only when the student is unworthy. Rav Dimi answers that the verse speaks of one who teaches a student who is not fit. -/
namespace Talmud.VinegarOnNiterForTheUnworthy
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "דימי", "ופשטיה", "דקרא", "במאי", "כתיב", "א\"ל", "בשונה", "לתלמיד", "שאינו", "הגון"]

abbrev vinegarOnNiter (teaches worthyStudent : Bool) := teaches && !worthyStudent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "לרב", "דימי"]) else
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["לרב", "דימי"]) else
  false

theorem textualCase (t w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 4).take 4 = ["ופשטיה", "דקרא", "במאי", "כתיב"]) ∧
    (vinegarOnNiter false w = false ∧ vinegarOnNiter t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

theorem consequence (t w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 9).take 4 = ["בשונה", "לתלמיד", "שאינו", "הגון"]) ∧
    (vinegarOnNiter t w = true ↔ t = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

end Talmud.VinegarOnNiterForTheUnworthy
