import VerifiedTalmud.Catalog
/-! 42a:14. Preserve the explicit Rav Haggai spelling without identifying him with the prophet. The passage distinguishes the bearer from the sage supported. The transmission formula marks agreement with Adda bar Ahava. The text does not distinguish the numbered namesakes. -/
namespace Talmud.HaggaiBringsASupportingBaraita
open Catalog

def words : List String := ["וכן", "כי", "אתא", "רב", "חגי", "מדרומא", "אתא", "ואייתי", "מתניתא", "בידיה", "כוותיה", "דרב", "אדא", "בר", "אהבה"]

inductive Role where | transmitter | supported deriving DecidableEq
abbrev designation (r : Role) := match r with | .transmitter => (words.drop 3).take 2 | .supported => words.drop 10

theorem textualCase  :
    ((words.drop 1).take 5 = ["כי", "אתא", "רב", "חגי", "מדרומא"]) ∧
    (designation .transmitter = ["רב","חגי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["מתניתא", "בידיה", "כוותיה", "דרב", "אדא", "בר", "אהבה"]) ∧
    (designation .supported = ["כוותיה","דרב","אדא","בר","אהבה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiBringsASupportingBaraita
