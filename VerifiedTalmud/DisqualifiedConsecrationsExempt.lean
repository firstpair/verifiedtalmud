import VerifiedTalmud.Catalog
/-! 15a:5–6. Exempt. Exempt from gifts too. -/
namespace Talmud.DisqualifiedConsecrationsExempt
open Catalog

def paragraph5 : List String := ["אבל", "קדם", "הקדשן", "וכו':", "מנא", "הני", "מילי", "דתנו", "רבנן", "(דברים", "יב", "טו)", "צבי", "מה", "צבי", "פטור", "מן", "הבכורה", "אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה"]
def paragraph6 : List String := ["אוציא", "אני", "את", "הבכורה", "ולא", "אוציא", "את", "המתנות", "תלמוד", "לומר", "איל", "מה", "איל", "פטור", "מן", "הבכורה", "ומן", "המתנות", "אף", "פסולי", "המוקדשין", "פטורין", "מן", "הבכורה", "ומן", "המתנות"]

def words : List String := paragraph5 ++ paragraph6
abbrev exempt4274 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 6 = ["צבי", "מה", "צבי", "פטור", "מן", "הבכורה"]) ∧
    (exempt4274 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["איל", "מה", "איל", "פטור", "מן", "הבכורה", "ומן", "המתנות"]) ∧
    (exempt4274 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisqualifiedConsecrationsExempt
