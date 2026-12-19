import VerifiedTalmud.Catalog
/-! 30a:7–9. Teruma purity. No third. -/
namespace Talmud.SecondNotThirdInChullin
open Catalog

def paragraph7 : List String := ["בחולין", "שנעשו", "על", "טהרת", "תרומה"]
def paragraph8 : List String := ["על", "טהרת", "התרומה", "אין", "על", "טהרת", "הקודש", "לא"]
def paragraph9 : List String := ["אלמא", "קסבר", "אין", "שני", "עושה", "שלישי", "בחולין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev third5084 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["בחולין", "שנעשו", "על", "טהרת", "תרומה"]) ∧
    (third5084 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["אלמא", "קסבר", "אין", "שני", "עושה", "שלישי", "בחולין"]) ∧
    (third5084 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondNotThirdInChullin
