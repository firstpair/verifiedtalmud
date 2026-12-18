import VerifiedTalmud.Catalog
/-! 19a:1–2. The flags say whether husband and paramour are the same. One husband, two paramours. -/
namespace Talmud.OneHusbandTwoParamours
open Catalog

def paragraph1 : List String := ["דכתיב", "זאת", "בשני", "אנשים", "ושני", "בועלין", "דכולי", "עלמא", "לא", "פליגי", "דהאשה", "שותה", "ושונה", "דכתיב", "תורת"]
def paragraph2 : List String := ["כי", "פליגי", "באיש", "אחד", "ושני", "בועלין", "בשני", "אנשים", "ובועל", "אחד"]

def words : List String := paragraph1 ++ paragraph2
abbrev drinksAgain3215 (sameHusband sameParamour : Bool) : Bool := !(sameHusband && sameParamour)

theorem textualCase  :
    ((words.drop 2).take 11 = ["בשני", "אנשים", "ושני", "בועלין", "דכולי", "עלמא", "לא", "פליגי", "דהאשה", "שותה", "ושונה"]) ∧
    (drinksAgain3215 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["כי", "פליגי", "באיש", "אחד", "ושני", "בועלין"]) ∧
    (drinksAgain3215 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneHusbandTwoParamours
