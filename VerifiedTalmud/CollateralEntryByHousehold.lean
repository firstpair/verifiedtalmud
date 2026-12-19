import VerifiedTalmud.Catalog
/-! 115a:4. The baraita prohibits entry to take collateral. Of the two households considered, only the guarantor’s permits entry for this purpose. -/
namespace Talmud.CollateralEntryByHousehold
open Catalog

def words : List String := ["ת\"ר", "(דברים", "כד,", "י)", "לא", "תבא", "אל", "ביתו", "לעבוט", "עבוטו", "לביתו", "אי", "אתה", "נכנס", "אבל", "אתה", "נכנס", "לביתו", "של", "ערב", "וכן", "הוא", "אומר", "(משלי", "כ,", "טז)", "לקח", "בגדו", "כי", "ערב", "זר", "וגו'"]

inductive Household where
  | borrower
  | guarantor
def mayEnter : Household → Bool
  | .borrower => false
  | .guarantor => true

theorem textualCase  :
    ((words.drop 10).take 4 = ["לביתו", "אי", "אתה", "נכנס"]) ∧
    (mayEnter .borrower = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Household) :
    ((words.drop 14).take 6 = ["אבל", "אתה", "נכנס", "לביתו", "של", "ערב"]) ∧
    (mayEnter h = true ↔ h = .guarantor) := by
  refine ⟨by decide, ?_⟩
  cases h <;> simp [mayEnter]

end Talmud.CollateralEntryByHousehold
