import VerifiedTalmud.Catalog
/-! 14a:4–5. Track haircutting and laundering during the service week in that order. Hold the concern about arriving unkempt constant and vary the occasion. -/
namespace Talmud.GroomingBeforeEnteringTheWatch
open Catalog

def paragraph4 : List String := ["כדתנן", "אנשי", "משמר", "ואנשי", "מעמד", "אסורין", "לספר", "ולכבס", "ובחמישי", "מותרין", "מפני", "כבוד", "השבת"]
def paragraph5 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "אלעזר", "מ\"ט", "כדי", "שלא", "יכנסו", "למשמרתן", "כשהן", "מנוולין", "הכא", "נמי", "כדי", "שלא", "יכנסו", "לרגל", "כשהן", "מנוולין"]

def words : List String := paragraph4 ++ paragraph5
abbrev permission (thursday : Bool) := (thursday, thursday)
abbrev rationale (watch : Bool) := if watch then "למשמרתן" else "לרגל"

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 14).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 1 = ["אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 8 = ["אסורין", "לספר", "ולכבס", "ובחמישי", "מותרין", "מפני", "כבוד", "השבת"]) ∧
    (permission t = (true, true) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 6 = ["כדי", "שלא", "יכנסו", "למשמרתן", "כשהן", "מנוולין"] ∧
     (words.drop 28).take 8 = ["הכא", "נמי", "כדי", "שלא", "יכנסו", "לרגל", "כשהן", "מנוולין"]) ∧
    (rationale true = "למשמרתן" ∧ rationale false = "לרגל") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomingBeforeEnteringTheWatch
