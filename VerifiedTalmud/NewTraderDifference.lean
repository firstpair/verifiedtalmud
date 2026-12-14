import VerifiedTalmud.Catalog
/-! 73a:3–4. The first flag marks Rav Pappa’s reason, that the market is opened to them; otherwise the reason is Rav Aḥa’s, a lower price. A new trader gains from the opened market but is not given a lower price; this reading of the difference is an assumption. -/
namespace Talmud.NewTraderDifference
open Catalog

def paragraph3 : List String := ["מאי", "טעמא", "רב", "פפא", "אמר", "ניחא", "להו", "דמגלו", "להו", "תרעא", "רב", "אחא", "בריה", "דרב", "איקא", "אמר", "ניחא", "להו", "דמוזלי", "גבייהו"]
def paragraph4 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "תגרא", "חדתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev benefit (marketOpened newTrader : Bool) := marketOpened || !newTrader

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 4 = ["רב", "פפא", "אמר", "ניחא"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 10).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 5).take 5 = ["ניחא", "להו", "דמגלו", "להו", "תרעא"]) ∧
    (benefit p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 22).take 4 = ["איכא", "בינייהו", "תגרא", "חדתא"]) ∧
    (benefit p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NewTraderDifference
