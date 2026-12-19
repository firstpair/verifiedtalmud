import VerifiedTalmud.Catalog
/-! 26b:1. Twice defiled. Husband and paramour. -/
namespace Talmud.TwiceDefiled
open Catalog

def words : List String := ["מהו", "דתימא", "(במדבר", "ה,", "יג)", "נטמאה", "נטמאה", "שני", "פעמים", "אחד", "לבעל", "ואחד", "לבועל", "היכא", "דקא", "מיתסרא", "בהא", "זנות", "אבל", "הא", "הואיל", "ואסורה", "וקיימא", "אימא", "לא", "קא", "משמע", "לן"]

abbrev forbidden3530 : Nat := 2

theorem textualCase  :
    ((words.drop 5).take 4 = ["נטמאה", "נטמאה", "שני", "פעמים"]) ∧
    (forbidden3530 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["אחד", "לבעל", "ואחד", "לבועל"]) ∧
    (forbidden3530 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwiceDefiled
