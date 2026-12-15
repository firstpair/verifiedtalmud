import VerifiedTalmud.Catalog
/-! 36b:3. False for reported use records failure under Rav. True in the other case records Hanina’s practice. The two reports both involve loss of material. Keep the apparent tension prior to resolution. -/
namespace Talmud.TwoKindsOfLossFromTheEtrog
open Catalog

def words : List String := ["איתמר", "אתרוג", "שנקבוהו", "עכברים", "אמר", "רב", "אין", "זה", "הדר", "איני", "והא", "ר'", "חנינא", "מטביל", "בה", "ונפיק", "בה", "ולר'", "חנינא", "קשיא", "מתני'"]

abbrev reportedUse (mice : Bool) := !mice

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 12).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "אין", "זה", "הדר"]) ∧
    (reportedUse true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 13).take 4 = ["מטביל", "בה", "ונפיק", "בה"]) ∧
    (v ≠ reportedUse true ∨ v ≠ reportedUse false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoKindsOfLossFromTheEtrog
