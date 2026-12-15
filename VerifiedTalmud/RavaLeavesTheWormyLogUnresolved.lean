import VerifiedTalmud.Catalog
/-! 85b:10. Rava considers treating unfitness itself as sufficient. The edition supplies the case of a wormy log, represented as a nonanimal. Among unfit items they differ exactly for nonanimals. The closing word leaves the question open. -/
namespace Talmud.RavaLeavesTheWormyLogUnresolved
open Catalog

def words : List String := ["בעי", "רבא", "הקדישו", "מהו", "שילקה", "עליו", "משום", "בעל", "מום", "כיון", "דפסול", "כבעל", "מום", "דמי", "או", "דלמא", "אין", "בעל", "מום", "אלא", "בבהמה", "תיקו:"]

abbrev withinRule (animalsOnly animal unfit : Bool) := unfit && (!animalsOnly || animal)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["כיון", "דפסול", "כבעל", "מום", "דמי"]) ∧
    (withinRule false false true = true ∧ withinRule true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["אין", "בעל", "מום", "אלא", "בבהמה", "תיקו:"]) ∧
    (withinRule false a true ≠ withinRule true a true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavaLeavesTheWormyLogUnresolved
