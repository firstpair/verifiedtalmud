import VerifiedTalmud.Catalog
/-! 5a:1–2. By all. Asked. -/
namespace Talmud.BarayataByAll
open Catalog

def paragraph1 : List String := ["וברייתא", "דברי", "הכל"]
def paragraph2 : List String := ["ולוקמא", "איפכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev all3934 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["וברייתא", "דברי", "הכל"]) ∧
    (all3934 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["ולוקמא", "איפכא"]) ∧
    (all3934 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarayataByAll
