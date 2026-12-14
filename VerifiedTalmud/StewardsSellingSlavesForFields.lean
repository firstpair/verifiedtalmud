import VerifiedTalmud.Catalog
/-! 52a:10–11. The first flag marks selling slaves to buy fields (rather than the reverse), the second Rabban Shimon ben Gamliel’s view, who forbids even this lest the fields prove insecure. The first flag marks a slave who pays his own value, the second Rebbi’s view. Stewards may not free slaves; Rebbi treats payment by the slave as a sale to him. -/
namespace Talmud.StewardsSellingSlavesForFields
open Catalog

def paragraph10 : List String := ["ואין", "אפוטרופין", "רשאין", "למכור", "שדות", "וליקח", "עבדים", "אבל", "מוכרין", "עבדים", "ולוקחין", "בהן", "שדות", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "לא", "למכור", "עבדים", "וליקח", "שדות", "מ\"ט", "דלמא", "לא", "משפיין"]
def paragraph11 : List String := ["ואין", "אפוטרופין", "רשאין", "להוציא", "עבדים", "לחירות", "אבל", "מוכרין", "אותן", "לאחרים", "ואחרים", "מוציאין", "אותן", "לחירות", "רבי", "אומר", "אומר", "אני", "אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא", "מפני", "שהוא", "כמוכרו", "לו"]

def words : List String := paragraph10 ++ paragraph11
abbrev maySell (slavesForFields rsbgView : Bool) := slavesForFields && !rsbgView
abbrev goesFree (selfPurchase rebbiView : Bool) := selfPurchase && rebbiView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabi» then decide ((words.drop 42).take 1 = ["רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 6 = ["אבל", "מוכרין", "עבדים", "ולוקחין", "בהן", "שדות"]) ∧
    (maySell true false = true ∧ maySell s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 46).take 6 = ["אף", "הוא", "נותן", "דמי", "עצמו", "ויוצא"]) ∧
    (goesFree true r = r ∧ goesFree false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.StewardsSellingSlavesForFields
