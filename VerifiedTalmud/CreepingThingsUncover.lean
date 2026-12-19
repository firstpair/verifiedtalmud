import VerifiedTalmud.Catalog
/-! 10a:1–2. Creatures uncover. The flag says whether as left; no concern. -/
namespace Talmud.CreepingThingsUncover
open Catalog

def paragraph1 : List String := ["מפני", "שדרכן", "של", "שרצים", "לגלות", "ואין", "דרכן", "לכסות"]
def paragraph2 : List String := ["(אי", "נמי", "טעמא", "דהניחה", "מגולה", "ובא", "ומצאה", "מכוסה", "מכוסה", "ובא", "ומצאה", "מגולה", "הא", "מצאה", "כמה", "שהניחה", "לא", "טומאה", "איכא", "ולא", "פסולה", "איכא)"]

def words : List String := paragraph1 ++ paragraph2
abbrev concern3941 (asLeft : Bool) : Bool := !asLeft

theorem textualCase  :
    ((words.drop 0).take 8 = ["מפני", "שדרכן", "של", "שרצים", "לגלות", "ואין", "דרכן", "לכסות"]) ∧
    (concern3941 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 10 = ["הא", "מצאה", "כמה", "שהניחה", "לא", "טומאה", "איכא", "ולא", "פסולה", "איכא)"]) ∧
    (concern3941 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingThingsUncover
