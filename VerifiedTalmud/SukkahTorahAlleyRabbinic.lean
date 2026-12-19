import VerifiedTalmud.Catalog
/-! 2a:4–5. Asked. The flag says whether a sukkah. -/
namespace Talmud.SukkahTorahAlleyRabbinic
open Catalog

def paragraph4 : List String := ["מאי", "שנא", "גבי", "סוכה", "דתני", "פסולה", "ומאי", "שנא", "גבי", "מבוי", "דתני", "תקנתא"]
def paragraph5 : List String := ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]

def words : List String := paragraph4 ++ paragraph5
abbrev torah4004 (sukkah : Bool) : Bool := sukkah

theorem textualCase  :
    ((words.drop 0).take 6 = ["מאי", "שנא", "גבי", "סוכה", "דתני", "פסולה"]) ∧
    (torah4004 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]) ∧
    (torah4004 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkahTorahAlleyRabbinic
