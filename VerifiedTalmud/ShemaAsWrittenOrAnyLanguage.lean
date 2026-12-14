import VerifiedTalmud.Catalog
/-! 17a:17. Rabbi requires Shema as it is written, in Hebrew. The first flag is recitation as written; the second Rabbi’s view. The Rabbis allow any language. -/
namespace Talmud.ShemaAsWrittenOrAnyLanguage
open Catalog

def words : List String := ["ק\"ש", "דתניא", "ק\"ש", "ככתבה", "דברי", "רבי", "וחכ\"א", "בכל", "לשון", "מ\"ט", "דרבי", "אמר", "קרא"]

abbrev fulfills (asWritten rabbiView : Bool) := asWritten || !rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 4 = ["ק\"ש", "ככתבה", "דברי", "רבי"]) ∧
    (fulfills h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 3 = ["וחכ\"א", "בכל", "לשון"]) ∧
    (fulfills h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShemaAsWrittenOrAnyLanguage
