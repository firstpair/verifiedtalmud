import VerifiedTalmud.Catalog
/-! 22a:4–5. The first flag marks a market day, the second selling in the market rather than going from door to door. Ravina lets them sell to outsiders; the Gemara limits this to market days and to the market itself. Plain Ravina is entered as ravina-(i). The amount is what they need to live on; the flag marks that they are still collecting debts in the town. Rav Kahana, who gives this ruling, is left unnamed until the catalog separates the Rav Kahana entries. -/
namespace Talmud.BasketSellersOnMarketDay
open Catalog

def paragraph4 : List String := ["הנהו", "דיקולאי", "דאייתו", "דיקלאי", "לבבל", "אתו", "בני", "מתא", "קא", "מעכבי", "עלויהו", "אתו", "לקמיה", "דרבינא", "אמר", "להו", "מעלמא", "אתו", "ולעלמא", "ליזבנו", "והני", "מילי", "ביומא", "דשוקא", "אבל", "בלא", "יומא", "דשוקא", "לא", "וביומא", "דשוקא", "נמי", "לא", "אמרינן", "אלא", "לזבוני", "בשוקא", "אבל", "לאהדורי", "לא"]
def paragraph5 : List String := ["הנהו", "עמוראי", "דאייתו", "עמרא", "לפום", "נהרא", "אתו", "בני", "מתא", "קא", "מעכבי", "עלויהו", "אתו", "לקמיה", "דרב", "כהנא", "אמר", "להו", "דינא", "הוא", "דמעכבי", "עלייכו", "אמרו", "ליה", "אית", "לן", "אשראי", "אמר", "להו", "זילו", "זבנו", "שיעור", "חיותייכו", "עד", "דעקריתו", "אשראי", "דידכו", "ואזליתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev outsiderMaySell (marketDay inMarket : Bool) : Bool := marketDay && inMarket
abbrev allowedSale (need : Nat) (collecting : Bool) : Nat := if collecting then need else 0

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 12).take 2 = ["לקמיה", "דרבינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 4 = ["מעלמא", "אתו", "ולעלמא", "ליזבנו"]) ∧
    (outsiderMaySell true m = m ∧ outsiderMaySell false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 69).take 4 = ["זילו", "זבנו", "שיעור", "חיותייכו"]) ∧
    (allowedSale n true = n ∧ allowedSale n false = 0) := by
  refine ⟨by decide, ?_⟩
  simp [allowedSale]

end Talmud.BasketSellersOnMarketDay
