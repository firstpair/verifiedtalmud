import VerifiedTalmud.Catalog
/-! 7a:2–3. “Through which” excludes teruma, whose violation carries no karet; flags: karet, teruma. Say it excludes defiling the Temple, which would then need a fixed offering; on the reading adopted, Temple defilement (karet, not teruma) is covered. -/
namespace Talmud.ThroughWhichExcludesTerumaOrTemple
open Catalog

def paragraph2 : List String := ["אמר", "קרא", "(ויקרא", "ה,", "ג)", "בה", "בה", "למעוטי", "תרומה"]
def paragraph3 : List String := ["אימא", "בה", "למעוטי", "מקדש", "דלא", "סגי", "ליה", "בקרבן", "עולה", "ויורד", "עד", "דמייתי", "קרבן", "קבוע"]

def words : List String := paragraph2 ++ paragraph3
abbrev slidingScale (karet teruma : Bool) : Bool := karet && !teruma

theorem textualCase  :
    ((words.drop 5).take 4 = ["בה", "בה", "למעוטי", "תרומה"]) ∧
    (slidingScale false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["אימא", "בה", "למעוטי", "מקדש"]) ∧
    (slidingScale true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThroughWhichExcludesTerumaOrTemple
