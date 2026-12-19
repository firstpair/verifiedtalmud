import VerifiedTalmud.Catalog
/-! 4b:3–5. Mostly olives. Halakha with support. -/
namespace Talmud.LandOfOliveMeasures
open Catalog

def paragraph3 : List String := ["(דברים", "ח,", "ח)", "ארץ", "זית", "שמן", "(ודבש)", "ארץ", "שכל", "שיעוריה", "כזיתים", "כל", "שיעוריה", "ס\"ד", "והאיכא", "הני", "דאמרן", "אלא", "אימא", "ארץ", "שרוב", "שיעוריה", "כזיתים"]
def paragraph4 : List String := ["דבש", "ככותבת", "הגסה", "ליום", "הכיפורים"]
def paragraph5 : List String := ["ותיסברא", "שיעורין", "מיכתב", "כתיבי", "אלא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev rabbinic4990 : Bool := true

theorem textualCase  :
    ((words.drop 17).take 6 = ["אלא", "אימא", "ארץ", "שרוב", "שיעוריה", "כזיתים"]) ∧
    (rabbinic4990 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["אלא", "הלכתא", "נינהו", "ואסמכינהו", "רבנן", "אקראי"]) ∧
    (rabbinic4990 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandOfOliveMeasures
