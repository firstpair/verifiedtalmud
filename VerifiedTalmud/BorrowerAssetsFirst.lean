import VerifiedTalmud.Catalog
/-! 174a:1. The flag records that the borrower has property. Both kinds of guarantor named in the passage are treated alike. This restates the ruling for the case the condition describes. -/
namespace Talmud.BorrowerAssetsFirst
open Catalog

def words : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אם", "יש", "נכסים", "ללוה", "אחד", "זה", "ואחד", "זה", "לא", "יפרע", "מהן"]

abbrev fromGuarantor (borrowerHasAssets : Bool) := !borrowerHasAssets

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 4 = ["אם", "יש", "נכסים", "ללוה"]) ∧
    (fromGuarantor h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 7 = ["אחד", "זה", "ואחד", "זה", "לא", "יפרע", "מהן"]) ∧
    (fromGuarantor true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowerAssetsFirst
