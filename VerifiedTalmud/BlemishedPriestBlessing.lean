import VerifiedTalmud.Catalog
/-! 27a:1–2. To a nazirite. The flag says whether the juxtaposition is a rabbinic support. It is a rabbinic support. -/
namespace Talmud.BlemishedPriestBlessing
open Catalog

def paragraph1 : List String := ["אי", "מה", "משרת", "בעל", "מום", "לא", "אף", "כהן", "מברך", "בעל", "מום", "לא", "הא", "איתקש", "לנזיר"]
def paragraph2 : List String := ["ומאי", "חזית", "דמקשת", "לקולא", "אקיש", "לחומרא", "אסמכתא", "נינהו", "מדרבנן", "ולקולא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev compareLenient2335 (rabbinic : Bool) := rabbinic

theorem textualCase  :
    ((words.drop 12).take 3 = ["הא", "איתקש", "לנזיר"]) ∧
    (compareLenient2335 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["אסמכתא", "נינהו", "מדרבנן", "ולקולא:"]) ∧
    (compareLenient2335 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedPriestBlessing
