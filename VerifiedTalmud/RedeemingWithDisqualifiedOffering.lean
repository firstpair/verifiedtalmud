import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:23–24. The flags mark a lamb and an animal that Scripture compares to the deer and the gazelle. They are compared to the deer and the gazelle, so the second flag is true. -/
namespace Talmud.RedeemingWithDisqualifiedOffering
open Catalog

def paragraph23 : List String := ["או", "דלמא", "כיון", "דלא", "תפיס", "פדיונו", "אפקועי", "איסורא", "בעלמא", "הוא"]
def paragraph24 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "מי", "זוטר", "מאי", "דכתיב", "בהו", "כצבי", "וכאיל", "מה", "צבי", "ואיל", "אין", "פודין", "אף", "פסולי", "המוקדשין", "אין", "פודין"]

def words : List String := paragraph23 ++ paragraph24
abbrev redeems (lamb likeDeer : Bool) := lamb && !likeDeer

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 12).take 4 = ["מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 6).take 4 = ["אפקועי", "איסורא", "בעלמא", "הוא"]) ∧
    (redeems l d = true ↔ l = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (words.drop 23).take 10 = ["מה", "צבי", "ואיל", "אין", "פודין", "אף", "פסולי", "המוקדשין", "אין", "פודין"]) ∧
    (redeems l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RedeemingWithDisqualifiedOffering
