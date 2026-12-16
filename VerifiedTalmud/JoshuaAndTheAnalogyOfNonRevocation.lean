import VerifiedTalmud.Catalog
/-! 53b:5. The objection denies return in Joshua’s case. Represent the precedent as an independent ground for continued status. The corrected comparison shares non-revocation. An expected return suffices in the present case regardless of whether it is itself the historical precedent. -/
namespace Talmud.JoshuaAndTheAnalogyOfNonRevocation
open Catalog

def words : List String := ["אם", "עתידין", "לחזור", "כמלחמת", "יהושע", "אינה", "בטילה", "מידי", "מלחמת", "יהושע", "מיהדר", "הדור", "ה\"ק", "אם", "עתידין", "לחזור", "הרי", "הוא", "כמלחמת", "יהושע", "ואין", "לה", "בטילה"]

abbrev comparison135 (expectedReturn precedent : Bool) := expectedReturn || precedent

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 7).take 5 = ["מידי", "מלחמת", "יהושע", "מיהדר", "הדור"]) ∧
    (comparison135 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 13).take 10 = ["אם", "עתידין", "לחזור", "הרי", "הוא", "כמלחמת", "יהושע", "ואין", "לה", "בטילה"]) ∧
    (comparison135 true p = comparison135 false true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JoshuaAndTheAnalogyOfNonRevocation
