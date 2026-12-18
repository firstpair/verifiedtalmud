import VerifiedTalmud.Catalog
/-! 52b:1–2. The flag says whether the enhancement came by itself. Also not doubled. -/
namespace Talmud.EnhancementByItself
open Catalog

def paragraph1 : List String := ["לאיתויי", "שבחא", "דממילא", "חפורה", "והוו", "שובלי", "שלפופי", "והוו", "תמרי:"]
def paragraph2 : List String := ["ולא", "בראוי", "כבמוחזק:", "לאיתויי", "נכסי", "דאבי", "אבא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev double3200 (byItself : Bool) : Bool := !byItself

theorem textualCase  :
    ((words.drop 0).take 3 = ["לאיתויי", "שבחא", "דממילא"]) ∧
    (double3200 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 7 = ["ולא", "בראוי", "כבמוחזק:", "לאיתויי", "נכסי", "דאבי", "אבא:"]) ∧
    (double3200 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnhancementByItself
