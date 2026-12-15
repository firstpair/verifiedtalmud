import VerifiedTalmud.Catalog
/-! 118b:10–11. The first flag says she claims her husband died first, the second that the son was known to exist when they left. With a known son, she is believed when she says the husband died first, which exempts her from levirate marriage as the husband’s mother. When the son is known only from her own word, she is believed when she says the son died first, which leaves her bound to the yavam; the other order is not believed. -/
namespace Talmud.WhoDiedFirstOverseas
open Catalog

def paragraph10 : List String := ["מתני׳", "האשה", "שהלכה", "היא", "ובעלה", "למדינת", "הים", "ובנה", "עמהם", "ובאת", "ואמרה", "מת", "בעלי", "ואחר", "כך", "מת", "בני", "נאמנת", "מת", "בני", "ואחר", "כך", "מת", "בעלי", "אינה", "נאמנת", "וחוששין", "לדבריה", "וחולצת", "ולא", "מתייבמת"]
def paragraph11 : List String := ["ניתן", "לי", "בן", "במדינת", "הים", "ואמרה", "מת", "בני", "ואחר", "כך", "מת", "בעלי", "נאמנת", "מת", "בעלי", "ואחר", "כך", "מת", "בני", "אינה", "נאמנת", "וחוששין", "לדבריה", "וחולצת", "ולא", "מתייבמת"]

def words : List String := paragraph10 ++ paragraph11
abbrev credible (husbandFirst sonKnown : Bool) : Bool := if sonKnown then husbandFirst else !husbandFirst

theorem textualCase (h : Bool) :
    ((words.drop 11).take 7 = ["מת", "בעלי", "ואחר", "כך", "מת", "בני", "נאמנת"]) ∧
    (credible h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 31).take 13 = ["ניתן", "לי", "בן", "במדינת", "הים", "ואמרה", "מת", "בני", "ואחר", "כך", "מת", "בעלי", "נאמנת"]) ∧
    (credible false false = true ∧ credible true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoDiedFirstOverseas
