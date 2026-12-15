import VerifiedTalmud.Catalog
/-! 78a:6. True denotes the woman released by halitza. The cited verse serves as support for the rabbinic rule in that case. Both cases appear in the scriptural argument. Test whether matching citation status forces the same legal classification. -/
namespace Talmud.TheSupportVerseAndTheSourceOfTheRule
open Catalog

def words : List String := ["וחלוצה", "דרבנן", "והתניא", "גרושה", "אין", "לי", "אלא", "גרושה", "חלוצה", "מנין", "תלמוד", "לומר", "ואשה", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]

inductive Level where | torah | rabbinic deriving DecidableEq
abbrev level (released : Bool) := if released then Level.rabbinic else Level.torah
abbrev cited (_released : Bool) := true

theorem textualCase  :
    ((words.drop 3).take 7 = ["גרושה", "אין", "לי", "אלא", "גרושה", "חלוצה", "מנין"] ∧
     (words.drop 13).take 4 = ["מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (level false = .torah ∧ level true = .rabbinic) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 10).take 7 = ["תלמוד", "לומר", "ואשה", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]) ∧
    (cited r = cited (!r) ∧ level r ≠ level (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSupportVerseAndTheSourceOfTheRule
