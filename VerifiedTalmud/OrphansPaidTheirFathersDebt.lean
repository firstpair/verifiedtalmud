import VerifiedTalmud.Catalog
/-! 91b:13–15. The variable p is what the orphans paid. The man owed one hundred dinars and left land worth fifty; after they paid fifty, fifty remained, and the creditor seized the land again. The first flag marks payment as fulfilling the mitzva to repay their father’s debt, the second that they said the fifty was the price of the land. Abaye ruled that the first payment was a mitzva and the creditor collects lawfully, unless they had said it was the land’s price, which would have removed him. -/
namespace Talmud.OrphansPaidTheirFathersDebt
open Catalog

def paragraph13 : List String := ["ההוא", "גברא", "דהוו", "מסקי", "ביה", "מאה", "זוזי", "שכיב", "שבק", "קטינא", "דארעא", "דהוה", "שויא", "חמשין", "זוזי", "אתא", "בעל", "חוב", "וקטריף", "ליה", "אזול", "יתמי", "יהבו", "ליה", "חמשין", "זוזי", "הדר", "קטריף", "לה"]
def paragraph14 : List String := ["אתו", "לקמיה", "דאביי", "אמר", "להן", "מצוה", "על", "היתומים", "לפרוע", "חוב", "אביהן", "הני", "קמאי", "מצוה", "עבדיתו", "השתא", "כי", "טריף", "בדין", "קטריף"]
def paragraph15 : List String := ["ולא", "אמרן", "דלא", "אמרו", "ליה", "הני", "חמשין", "זוזי", "דמי", "דארעא", "קטינא", "אבל", "אמרו", "ליה", "הני", "חמשין", "זוזי", "דמי", "ארעא", "קטינא", "סלוקי", "סלקוה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev remaining (debt paid : Nat) : Nat := debt - paid
abbrev mayCollectAgain (paidAsMitzva saidLandPrice : Bool) : Bool := paidAsMitzva && !saidLandPrice

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 31).take 1 = ["דאביי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["דהוו", "מסקי", "ביה", "מאה", "זוזי"]) ∧
    (p = 50 → remaining 100 p = 50) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 6 = ["מצוה", "על", "היתומים", "לפרוע", "חוב", "אביהן"]) ∧
    (mayCollectAgain true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OrphansPaidTheirFathersDebt
