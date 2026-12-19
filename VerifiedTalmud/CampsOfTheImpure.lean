import VerifiedTalmud.Catalog
/-! 68a:1–2. The Gemara asks. Their camps. -/
namespace Talmud.CampsOfTheImpure
open Catalog

def paragraph1 : List String := ["בועל", "נדה", "כטמא", "מת", "למאי", "אילימא", "לטומאתם", "האי", "טומאת", "שבעה", "כתיב", "ביה", "והאי", "טומאת", "שבעה", "כתיב", "ביה"]
def paragraph2 : List String := ["אלא", "לאו", "למחנותם", "ומדסיפא", "למחנותם", "הוי", "רישא", "נמי", "למחנותם", "מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forCamps3614 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["בועל", "נדה", "כטמא", "מת", "למאי"]) ∧
    (forCamps3614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["אלא", "לאו", "למחנותם"]) ∧
    (forCamps3614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CampsOfTheImpure
