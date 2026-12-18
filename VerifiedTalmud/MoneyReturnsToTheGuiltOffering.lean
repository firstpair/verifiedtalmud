import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:8–10. The discussion distinguishes the departure of Joiarib without demanding payment. The flags mark whether the offering remains and whether claims were waived. One might have thought they waived their claims against each other; the baraita teaches that since they did not demand, the original rule applies, so the outcome turns only on whether the offering is extant. -/
namespace Talmud.MoneyReturnsToTheGuiltOffering
open Catalog

def paragraph8 : List String := ["והא", "רבי", "יהודה", "יחזיר", "כסף", "אצל", "אשם", "אית", "ליה", "הכא", "במאי", "עסקינן", "כגון", "דנפק", "משמרתו", "דיהויריב", "ולא", "תבעו", "והא", "קמ\"ל", "דאחולי", "אחילו", "גבייהו"]
def paragraph9 : List String := ["תניא", "אידך", "אמר", "רבי", "לדברי", "רבי", "יהודה", "אם", "קיים", "אשם", "יחזור", "כסף", "אצל", "אשם", "פשיטא", "הכי", "אית", "ליה"]
def paragraph10 : List String := ["הכא", "במאי", "עסקינן", "כגון", "דנפיק", "משמרתם", "דהני", "ודהני", "ולא", "תבעו", "מהו", "דתימא", "אחולי", "גבי", "הדדי", "קמ\"ל", "דאמרינן", "כיון", "דלא", "תבעי", "להדרו", "ברישא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev moneyReturns (offeringExtant waived : Bool) := offeringExtant && !waived

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 25).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «yehoyariv» then decide ((words.drop 15).take 1 = ["דיהויריב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «yehoyariv» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 12 = ["אמר", "רבי", "לדברי", "רבי", "יהודה", "אם", "קיים", "אשם", "יחזור", "כסף", "אצל", "אשם"]) ∧
    (moneyReturns true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 5 = ["דאמרינן", "כיון", "דלא", "תבעי", "להדרו"]) ∧
    (moneyReturns e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MoneyReturnsToTheGuiltOffering
