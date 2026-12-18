import VerifiedTalmud.Catalog
/-! 64a:1. The flag says whether punishment is at stake. No. -/
namespace Talmud.FatherCredibleForVows
open Catalog

def words : List String := ["נאמן", "לנדרים", "ולחרמים", "ולהקדשות", "ולערכים", "אבל", "לא", "למכות", "ולעונשין"]

abbrev credible2962 (punishment : Bool) : Bool := !punishment

theorem textualCase  :
    ((words.drop 0).take 5 = ["נאמן", "לנדרים", "ולחרמים", "ולהקדשות", "ולערכים"]) ∧
    (credible2962 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["אבל", "לא", "למכות", "ולעונשין"]) ∧
    (credible2962 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherCredibleForVows
