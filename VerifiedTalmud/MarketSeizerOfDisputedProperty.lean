import VerifiedTalmud.Catalog
/-! 35b:2–3. The first flag selects Rav Ashi’s view; the second says an outsider from the market seized the disputed property. The Nehardeans leave it with him, citing Rabbi Ḥiyya’s teaching that a robber of the public is not called a robber. Rav Ashi holds he is called a robber and the property is taken from him; Rabbi Ḥiyya’s phrase only means the theft cannot be returned to a definite owner. -/
namespace Talmud.MarketSeizerOfDisputedProperty
open Catalog

def paragraph2 : List String := ["אמרי", "נהרדעי", "אם", "בא", "אחד", "מן", "השוק", "והחזיק", "בה", "אין", "מוציאין", "אותה", "מידו", "דתני", "רבי", "חייא", "גזלן", "של", "רבים", "לאו", "שמיה", "גזלן"]
def paragraph3 : List String := ["רב", "אשי", "אמר", "לעולם", "שמיה", "גזלן", "ומאי", "לא", "שמיה", "גזלן", "שלא", "ניתן", "להשבון:"]

def words : List String := paragraph2 ++ paragraph3
abbrev takenFromSeizer (ashiView seizedFromMarket : Bool) : Bool := ashiView && seizedFromMarket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 3 = ["דתני", "רבי", "חייא"]) else
  if p = «rav-ashi» then decide ((words.drop 22).take 4 = ["רב", "אשי", "אמר", "לעולם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 4 = ["אין", "מוציאין", "אותה", "מידו"]) ∧
    (takenFromSeizer false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 3 = ["לעולם", "שמיה", "גזלן"]) ∧
    (takenFromSeizer true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MarketSeizerOfDisputedProperty
