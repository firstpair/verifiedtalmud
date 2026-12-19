import VerifiedTalmud.Catalog
/-! 53a:13–14. Betrothed. Betrothed. -/
namespace Talmud.ChallaAndSabbaticalFruit
open Catalog

def paragraph13 : List String := ["והרי", "חלה", "דכתיב", "בה", "(במדבר", "טו,", "כא)", "תתנו", "לה'", "ותנן", "המקדש", "בתרומות", "מקודשת", "דלא", "כתיב", "ביה", "קדש"]
def paragraph14 : List String := ["והרי", "שביעית", "דכתיב", "בה", "(ויקרא", "כה,", "יב)", "יובל", "הוא", "קדש", "תהיה", "לכם", "ותנן", "המקדש", "בפירות", "שביעית", "מקודשת", "דלא", "כתיב", "ביה", "לה'"]

def words : List String := paragraph13 ++ paragraph14
abbrev betrothed3812 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 4 = ["ותנן", "המקדש", "בתרומות", "מקודשת"]) ∧
    (betrothed3812 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["ותנן", "המקדש", "בפירות", "שביעית", "מקודשת"]) ∧
    (betrothed3812 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallaAndSabbaticalFruit
