import VerifiedTalmud.Catalog
/-! 123b:3. The flag says whether it has a knot. Not susceptible. -/
namespace Talmud.OliveReedWithAKnot
open Catalog

def words : List String := ["מתני׳", "קנה", "של", "זיתים", "אם", "יש", "קשר", "בראשו", "מקבל", "טומאה", "ואם", "לאו", "אין", "מקבל", "טומאה", "בין", "כך", "ובין", "כך", "ניטל", "בשבת:"]

abbrev susceptible3454 (knot : Bool) : Bool := knot

theorem textualCase  :
    ((words.drop 1).take 9 = ["קנה", "של", "זיתים", "אם", "יש", "קשר", "בראשו", "מקבל", "טומאה"]) ∧
    (susceptible3454 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ואם", "לאו", "אין", "מקבל", "טומאה"]) ∧
    (susceptible3454 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveReedWithAKnot
