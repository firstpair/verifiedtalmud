import VerifiedTalmud.Catalog
/-! 10a:4–5. The first flag says the liquid is water, wine or milk, the second that it stood exposed long enough for a snake to come and drink. Rabbi Yitzḥak son of Rav Yehuda measures “nearby” as from under the handle of the vessel. If the period ended when the snake drank, the owner would have seen it, and there would be no doubt. So the period covers emerging, drinking and returning to its hole; any return time lengthens it. -/
namespace Talmud.ExposedLiquidSnakeReturn
open Catalog

def paragraph4 : List String := ["תנן", "התם", "ג'", "משקין", "אסורין", "משום", "גלוי", "מים", "ויין", "וחלב", "כמה", "ישהו", "ויהיו", "אסורין", "כדי", "שיצא", "הרחש", "ממקום", "קרוב", "וישתה", "וכמה", "מקום", "קרוב", "א\"ר", "יצחק", "בריה", "דרב", "יהודה", "כדי", "שיצא", "מתחת", "אוזן", "כלי", "וישתה"]
def paragraph5 : List String := ["ישתה", "הא", "קא", "חזי", "ליה", "אלא", "ישתה", "ויחזור", "לחורו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev forbiddenLiquid (waterWineMilk exposedLongEnough : Bool) : Bool := waterWineMilk && exposedLongEnough
abbrev exposureTime (emerge drink back : Nat) : Nat := emerge + drink + back

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 24).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 3).take 7 = ["משקין", "אסורין", "משום", "גלוי", "מים", "ויין", "וחלב"]) ∧
    (forbiddenLiquid true true = true ∧ forbiddenLiquid false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e d b : Nat) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 35).take 7 = ["הא", "קא", "חזי", "ליה", "אלא", "ישתה", "ויחזור"]) ∧
    (exposureTime e d b ≥ e + d ∧ (b > 0 → exposureTime e d b > e + d)) := by
  refine ⟨by decide, ?_⟩
  unfold exposureTime
  omega

end Talmud.ExposedLiquidSnakeReturn
