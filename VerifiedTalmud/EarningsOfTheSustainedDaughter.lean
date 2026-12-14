import VerifiedTalmud.Catalog
/-! 43a:3–5. If the brothers stand in place of the father, her earnings go to them as they go to a father. A widow sustained from the orphans’ property gives her earnings to them; without that sustenance they do not take them. -/
namespace Talmud.EarningsOfTheSustainedDaughter
open Catalog

def paragraph3 : List String := ["בעא", "מיניה", "רבי", "אבינא", "מרב", "ששת", "בת", "הניזונת", "מן", "האחין", "מעשה", "ידיה", "למי"]
def paragraph4 : List String := ["במקום", "אב", "קיימי", "מה", "התם", "מעשה", "ידיה", "לאב", "ה\"נ", "מעשה", "ידיה", "לאחין", "או", "דלמא", "לא", "דמי", "לאב", "התם", "מדידיה", "מיתזנא", "הכא", "לאו", "מדידהו", "מיתזנא"]
def paragraph5 : List String := ["א\"ל", "תניתוה", "אלמנה", "ניזונת", "מנכסי", "יתומים", "ומעשה", "ידיה", "שלהן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev earningsToBrothers (sustainedByBrothers likeFather : Bool) := sustainedByBrothers && likeFather
abbrev earningsToOrphans (widowSustained fromOrphansEstate : Bool) := widowSustained && fromOrphansEstate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 3).take 1 = ["אבינא"]) else
  if p = «rav-sheshet» then decide ((words.drop 4).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 8 = ["במקום", "אב", "קיימי", "מה", "התם", "מעשה", "ידיה", "לאב"]) ∧
    (earningsToBrothers true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-avina» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 7 = ["אלמנה", "ניזונת", "מנכסי", "יתומים", "ומעשה", "ידיה", "שלהן"]) ∧
    (earningsToOrphans true true = true ∧ earningsToOrphans w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EarningsOfTheSustainedDaughter
