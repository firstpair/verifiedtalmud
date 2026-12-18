import VerifiedTalmud.Catalog
/-! 23a:1. The flag says whether it stands without the tree. Yes. -/
namespace Talmud.SukkaStandsWithoutTheTree
open Catalog

def words : List String := ["זה", "הכלל", "כל", "שינטל", "האילן", "ויכולה", "לעמוד", "בפני", "עצמה", "כשרה", "ועולין", "לה", "ביום", "טוב:"]

abbrev fit2931 (standsAlone : Bool) : Bool := standsAlone

theorem textualCase  :
    ((words.drop 0).take 10 = ["זה", "הכלל", "כל", "שינטל", "האילן", "ויכולה", "לעמוד", "בפני", "עצמה", "כשרה"]) ∧
    (fit2931 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ועולין", "לה", "ביום", "טוב:"]) ∧
    (fit2931 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaStandsWithoutTheTree
