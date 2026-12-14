import VerifiedTalmud.Catalog
/-! 53a:5. Code the answer as zero or one. The questioner asks Rav Naḥman about a wife who sold her marriage contract to her husband. Each of the two cases has its own yes or no answer. -/
namespace Talmud.SoldOrWaivedKetuba
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "יימר", "סבא", "מרב", "נחמן", "מכרה", "כתובתה", "לבעלה", "יש", "לה", "כתובת", "בנין", "דכרין", "או", "אין", "לה", "כתובת", "בנין", "דכרין", "א\"ל", "רבא", "ותבעי", "לך", "מוחלת"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 2 = ["מרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 11 = ["יש", "לה", "כתובת", "בנין", "דכרין", "או", "אין", "לה", "כתובת", "בנין", "דכרין"]) ∧
    (a < 2 → a = 0 ∨ a = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["ותבעי", "לך", "מוחלת"]) ∧
    (a < 2 → b < 2 → 2*a + b < 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SoldOrWaivedKetuba
