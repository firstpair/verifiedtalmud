import VerifiedTalmud.Catalog
/-! 13b:3–4. The first flag marks a stated wish for the milk and the second a stated objection. With no stated wish, it does so only when there was no objection, because a child’s mind is close to milk. -/
namespace Talmud.MilkAndTheChildsWish
open Catalog

def paragraph3 : List String := ["אי", "הכי", "קשיא", "הא", "מתניתא", "ואמר", "רבא", "מטמא", "בין", "לרצון", "ובין", "שלא", "לרצון"]
def paragraph4 : List String := ["מי", "סברת", "שלא", "לרצון", "דאמר", "דלא", "ניחא", "ליה", "לא", "מאי", "שלא", "לרצון", "דאמר", "דדעתיה", "דתינוק", "קריבא", "לגבי", "חלב", "אבל", "אמר", "לא", "ניחא", "ליה", "טהור:"]

def words : List String := paragraph3 ++ paragraph4
abbrev susceptible (wishStated objected : Bool) := wishStated || !objected

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 3 = ["ואמר", "רבא", "מטמא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["מטמא", "בין", "לרצון", "ובין", "שלא", "לרצון"]) ∧
    (susceptible w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 6 = ["אבל", "אמר", "לא", "ניחא", "ליה", "טהור:"]) ∧
    (susceptible false o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MilkAndTheChildsWish
