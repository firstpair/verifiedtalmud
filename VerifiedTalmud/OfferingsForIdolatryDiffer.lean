import VerifiedTalmud.Catalog
/-! 62a:25–27. There the anointed priest brings a bull, the prince a goat and the individual a lamb or female goat; the first flag marks idol worship. All agree the anointed priest brings a female goat like an individual, so the Leviticus 4 verses cannot be about idol worship. -/
namespace Talmud.OfferingsForIdolatryDiffer
open Catalog

def paragraph25 : List String := ["ומי", "מצית", "מוקמת", "להני", "קראי", "בעבודת", "כוכבים", "דאילו", "הכא", "כתיב", "במשיח", "פר", "ובנשיא", "שעיר", "וביחיד", "כשבה", "ושעירה"]
def paragraph26 : List String := ["ואילו", "בעבודת", "כוכבים", "תנן", "ושוין", "שבשעירה", "כיחיד"]
def paragraph27 : List String := ["ותו", "לא", "מידי"]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27
abbrev offering (idolatry anointed : Bool) : String := if idolatry then "female goat" else if anointed then "bull" else "female lamb or goat"

theorem textualCase  :
    ((words.drop 10).take 4 = ["במשיח", "פר", "ובנשיא", "שעיר"]) ∧
    (offering false true = "bull" ∧ offering false false = "female lamb or goat") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["ושוין", "שבשעירה", "כיחיד"]) ∧
    (offering true true = offering true false ∧ offering true true ≠ offering false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsForIdolatryDiffer
