import VerifiedTalmud.Catalog
/-! 44b:16. Rav Anan reports two rulings from Shmuel. A true flag marks Rav’s view that the field is sold and then released. A false flag marks Shmuel’s view that it is not sold at all. -/
namespace Talmud.JubileeYearSale
open Catalog

def words : List String := ["אמר", "רב", "ענן", "שמעית", "מיניה", "דמר", "שמואל", "תרתי", "חדא", "הך", "ואידך", "דאיתמר", "המוכר", "שדהו", "בשנת", "היובל", "עצמה", "רב", "אמר", "מכורה", "ויוצאה", "ושמואל", "אמר", "אינה", "מכורה", "כל", "עיקר"]

abbrev sold (ravView : Bool) := ravView

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 2).take 1 = ["ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["דמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["רב", "אמר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["שמעית", "מיניה", "דמר", "שמואל", "תרתי"]) ∧
    (k = 2 → k - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 10 = ["רב", "אמר", "מכורה", "ויוצאה", "ושמואל", "אמר", "אינה", "מכורה", "כל", "עיקר"]) ∧
    (sold a ≠ sold b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JubileeYearSale
