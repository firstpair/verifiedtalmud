import VerifiedTalmud.Catalog
/-! 48b:9–10. The flags mark whether the debt is the buyer’s or the seller’s. Either way the creditor has a claim on the field: as the debtor’s own share, or as property pledged to him before the sale. The first flag marks recourse to the debtor himself, the second to his property. A person’s property is his guarantor, so the creditor reaches it even without the person. -/
namespace Talmud.TwoNamedYosefBenShimon
open Catalog

def paragraph9 : List String := ["א\"ר", "ירמיה", "זאת", "אומרת", "שני", "יוסף", "בן", "שמעון", "שהיו", "בעיר", "אחת", "ולקח", "אחד", "מהם", "שדה", "מחבירו", "בעל", "חוב", "גובה", "ממנו", "דאמר", "ליה", "אי", "בדידך", "מסיקנא", "מנתא", "דידך", "קא", "שקילנא", "ואי", "בחברך", "מסיקנא", "משתעבדא", "לי", "מקמי", "דידך"]
def paragraph10 : List String := ["אמר", "רבא", "מכדי", "נכסוהי", "דבר", "איניש", "אינון", "ערבין", "ביה", "וכולה", "כלישנא", "קמא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev collects (buyerOwes sellerOwes : Bool) : Bool := buyerOwes || sellerOwes
abbrev reachable (person property : Bool) : Bool := person || property

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["א\"ר", "ירמיה", "זאת"]) else
  if p = «rava» then decide ((words.drop 36).take 3 = ["אמר", "רבא", "מכדי"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 7 = ["אי", "בדידך", "מסיקנא", "מנתא", "דידך", "קא", "שקילנא"]) ∧
    (collects true s = true ∧ collects b true = true ∧ collects false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (p q : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["נכסוהי", "דבר", "איניש", "אינון", "ערבין", "ביה"]) ∧
    (reachable false true = true ∧ (reachable p q = false ↔ p = false ∧ q = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.TwoNamedYosefBenShimon
