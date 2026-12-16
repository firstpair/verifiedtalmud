import VerifiedTalmud.Catalog
/-! 13b:1. The first clause concerns standard teruma and specifies the granary and winepress. The identical closing phrase carries over the processing requirement. -/
namespace Talmud.GranaryAndPressComparison
open Catalog

def words : List String := ["אלא", "מן", "הגורן", "ומן", "היקב", "כך", "תרומת", "מעשר", "אינה", "ניטלת", "אלא", "מן", "הגורן", "ומן", "היקב"]

abbrev standard524 := (words.drop 1).take 4
abbrev tithe524 := (words.drop 11).take 4

theorem textualCase  :
    ((words.drop 0).take 5 = ["אלא", "מן", "הגורן", "ומן", "היקב"]) ∧
    (standard524 = ["מן", "הגורן", "ומן", "היקב"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 10 = ["כך", "תרומת", "מעשר", "אינה", "ניטלת", "אלא", "מן", "הגורן", "ומן", "היקב"]) ∧
    (tithe524 = standard524) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GranaryAndPressComparison
