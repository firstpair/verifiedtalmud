import VerifiedTalmud.Catalog
/-! 50a:3–5. Assume the sole seller dies first. The Usha enactment supplies the husband’s recovery in the wife’s sale. Compare a joint sale outside the marriage with a sale by the wife directly to her husband. -/
namespace Talmud.UsufructSaleAndSurvivorRecovery
open Catalog

def paragraph3 : List String := ["אלא", "למעוטי", "נכסי", "מלוג", "האמר", "אמימר", "איש", "ואשה", "שמכרו", "בנכסי", "מלוג", "לא", "עשו", "ולא", "כלום"]
def paragraph4 : List String := ["כי", "איתמר", "דאמימר", "היכא", "דזבין", "איהו", "ומית", "אתיא", "איהי", "ומפקא", "א\"נ", "זבנה", "איהי", "ומתה", "אתא", "איהו", "ומפיק", "בתקנתא", "דרבנן", "וכדר'", "יוסי", "בר", "חנינא", "דאמר", "רבי", "יוסי", "בר", "חנינא", "באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]
def paragraph5 : List String := ["אבל", "היכא", "דזבינו", "תרוייהו", "לעלמא", "א\"נ", "זבנה", "איהי", "לדידיה", "זבינה", "זביני"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev recover (husbandSold wifeSold : Bool) := husbandSold != wifeSold
abbrev effective (both toHusband : Bool) := both || toHusband

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 5).take 1 = ["אמימר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 39).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 11 = ["האמר", "אמימר", "איש", "ואשה", "שמכרו", "בנכסי", "מלוג", "לא", "עשו", "ולא", "כלום"] ∧
     (words.drop 15).take 7 = ["כי", "איתמר", "דאמימר", "היכא", "דזבין", "איהו", "ומית"] ∧
     (words.drop 38).take 7 = ["דאמר", "רבי", "יוסי", "בר", "חנינא", "באושא", "התקינו"]) ∧
    (recover h (!h) = true ∧ recover true true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 54).take 11 = ["אבל", "היכא", "דזבינו", "תרוייהו", "לעלמא", "א\"נ", "זבנה", "איהי", "לדידיה", "זבינה", "זביני"]) ∧
    (effective true t = true ∧ effective t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UsufructSaleAndSurvivorRecovery
