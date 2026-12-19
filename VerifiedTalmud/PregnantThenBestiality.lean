import VerifiedTalmud.Catalog
/-! 47a:1–2. The flag says whether pregnancy came first. The dispute is the reverse. -/
namespace Talmud.PregnantThenBestiality
open Catalog

def paragraph1 : List String := ["אבל", "עיברו", "ולבסוף", "נרבעו", "ד\"ה", "אסורין", "וה\"נ", "כעיברו", "ולבסוף", "נרבעו", "דמי"]
def paragraph2 : List String := ["איכא", "דאמרי", "מחלוקת", "כשנרבעו", "ולבסוף", "עיברו", "אבל", "עיברו", "ולבסוף", "נרבעו", "ד\"ה", "אסור", "והני", "נמי", "כי", "עיברו", "ולבסוף", "נרבעו", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden3531 (pregnantFirst : Bool) : Bool := pregnantFirst

theorem textualCase  :
    ((words.drop 0).take 6 = ["אבל", "עיברו", "ולבסוף", "נרבעו", "ד\"ה", "אסורין"]) ∧
    (forbidden3531 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["איכא", "דאמרי", "מחלוקת", "כשנרבעו", "ולבסוף", "עיברו"]) ∧
    (forbidden3531 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PregnantThenBestiality
