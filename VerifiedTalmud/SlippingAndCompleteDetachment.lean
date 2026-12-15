import VerifiedTalmud.Catalog
/-! 102b:9. Compare the two Shabbat rulings solely as to returning a displaced bandage to its previous position. Both slips leave partial attachment. The text describes opposite directions of correction. -/
namespace Talmud.SlippingAndCompleteDetachment
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "רטיה", "שפרשה", "מעל", "גבי", "מכה", "מחזירין", "בשבת", "ר'", "יהודה", "אומר", "הוחלקה", "למטה", "דוחקה", "למעלה", "למעלה", "דוחקה", "למטה", "ומגלה", "מקצת", "הרטיה", "ומקנח", "פי", "המכה", "וחוזר", "ומגלה", "מקצת", "רטיה", "ומקנח", "פי", "המכה"]

inductive State where | up | down | detached deriving DecidableEq
abbrev allowed (yehuda : Bool) (s : State) := yehuda = false ∨ s ≠ .detached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s : State) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 7 = ["רטיה", "שפרשה", "מעל", "גבי", "מכה", "מחזירין", "בשבת"]) ∧
    ((allowed false s ∧ ¬ allowed true s) ↔ s = .detached) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 10 = ["ר'", "יהודה", "אומר", "הוחלקה", "למטה", "דוחקה", "למעלה", "למעלה", "דוחקה", "למטה"]) ∧
    (allowed true .up ∧ allowed true .down ∧ ¬ allowed true .detached) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlippingAndCompleteDetachment
