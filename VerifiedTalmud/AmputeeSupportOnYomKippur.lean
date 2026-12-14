import VerifiedTalmud.Catalog
/-! 78b:2–3. Each rule answers whether he may go out with it. The baraita adds that both forbid it on Yom Kippur. The flag records padding. Rava rejects this with three objections, including the practice of Rabba bar Rav Huna. -/
namespace Talmud.AmputeeSupportOnYomKippur
open Catalog

def paragraph2 : List String := ["מתיב", "רמי", "בר", "חמא", "הקיטע", "יוצא", "בקב", "שלו", "דברי", "רבי", "מאיר", "ור'", "יוסי", "אוסר", "ותני", "עלה", "ושוין", "שאסור", "לצאת", "בו", "ביום", "הכפורים", "אמר", "אביי", "התם", "דאית", "ביה", "כתיתין", "ומשום", "תענוג"]
def paragraph3 : List String := ["אמר", "ליה", "רבא", "ואי", "לאו", "מנא", "הוא", "כתיתין", "משוי", "ליה", "מנא", "ועוד", "כל", "תענוג", "דלאו", "מנעל", "הוא", "ביוה\"כ", "מי", "אסור", "והא", "רבה", "בר", "רב", "הונא", "הוה", "כריך", "סודרא", "אכרעיה", "ונפיק", "ועוד", "מדקתני", "סיפא", "אם", "יש", "לו", "בית", "קבול", "כתיתין", "טמא", "מכלל", "דרישא", "לאו", "בדאית", "ליה", "כתיתין", "עסקינן"]

def words : List String := paragraph2 ++ paragraph3
abbrev meirOut (_s : Bool) := true
abbrev yoseOut (_s : Bool) := false
abbrev abayeForbids (pads : Bool) := pads

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 2 = ["ור'", "יוסי"]) else
  if p = «abaye» then decide ((words.drop 22).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 51).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 4).take 7 = ["הקיטע", "יוצא", "בקב", "שלו", "דברי", "רבי", "מאיר"]) ∧
    (meirOut s ≠ yoseOut s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 25).take 5 = ["דאית", "ביה", "כתיתין", "ומשום", "תענוג"]) ∧
    (abayeForbids p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AmputeeSupportOnYomKippur
