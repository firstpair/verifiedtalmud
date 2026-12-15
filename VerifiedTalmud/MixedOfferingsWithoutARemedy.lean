import VerifiedTalmud.Catalog
/-! 76a:5–8. The first flag marks a mixture that has a remedy, the second that the items are mixed. Mixed offerings can be left to graze until blemished; the mixed foods have no such remedy. Like a piece mixed among pieces, they have no remedy, so they are eaten under the stricter of the two rules. Rabbi Shimon of the mishna is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.MixedOfferingsWithoutARemedy
open Catalog

def paragraph5 : List String := ["ולאו", "מי", "אותביתיה", "ממתני'", "דמתיר", "רבי", "שמעון", "ואמר", "לי", "דאיערב", "הכא", "נמי", "דאיערב"]
def paragraph6 : List String := ["אי", "דאיערב", "מאי", "טעמייהו", "דרבנן", "מידי", "דהוה", "אאשם", "ושלמים"]
def paragraph7 : List String := ["מי", "דמי", "התם", "אית", "ליה", "תקנתא", "ברעייה", "הא", "לית", "ליה", "תקנתא", "ברעייה"]
def paragraph8 : List String := ["הא", "לא", "דמי", "אלא", "לחתיכה", "שבחתיכות", "דכיון", "דלית", "תקנתא", "דאוכל", "כחמור", "שבהן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev eatAsStricter (hasRemedy mixed : Bool) : Bool := mixed && !hasRemedy

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["דמתיר", "רבי", "שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 5 = ["התם", "אית", "ליה", "תקנתא", "ברעייה"]) ∧
    (eatAsStricter true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 3 = ["דאוכל", "כחמור", "שבהן"]) ∧
    (eatAsStricter false true = true ∧ eatAsStricter false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedOfferingsWithoutARemedy
