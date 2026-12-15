import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:1–3. Model only the presence of a surviving sacred status in Mar Zutra’s comparison with Rami bar Hama. In the objection, the offering retains sanctity after sprinkling and the annulled vow does not. A second report accepts the comparison. -/
namespace Talmud.OriginalStateAndResidualSanctity
open Catalog

def paragraph1 : List String := ["מר", "זוטרא", "בריה", "דרב", "מרי", "אמר", "האי", "היינו", "דרמי", "בר", "חמא", "דבעי", "רמי", "בר", "חמא", "הרי", "עלי", "כבשר", "זבח", "שלמים", "מהו"]
def paragraph2 : List String := ["כי", "מתפיס", "איניש", "בעיקרא", "מתפיס", "או", "דלמא", "בצננא", "מתפיס"]
def paragraph3 : List String := ["מי", "דמי", "התם", "כיון", "דאמר", "הרי", "עלי", "כבשר", "זבח", "שלמים", "אע\"ג", "דלאחר", "שנזרק", "דמו", "מצי", "אכיל", "ליה", "בחוץ", "מיקדש", "קדיש", "אבל", "הכא", "אי", "ס\"ד", "בצננא", "קא", "מתפיס", "הא", "הפר", "לה", "בעלה", "איכא", "דאמרי", "היינו", "דרמי", "בר", "חמא", "ודאי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev referenceStatus (initial residual : Bool) := initial || residual

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 0).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  if p = «rami-b-hama» then decide ((words.drop 12).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"] ∧
     (words.drop 11).take 4 = ["דבעי", "רמי", "בר", "חמא"] ∧
     (words.drop 24).take 6 = ["בעיקרא", "מתפיס", "או", "דלמא", "בצננא", "מתפיס"]) ∧
    (referenceStatus true r ≠ referenceStatus false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 48).take 2 = ["מיקדש", "קדיש"] ∧
     (words.drop 57).take 11 = ["הא", "הפר", "לה", "בעלה", "איכא", "דאמרי", "היינו", "דרמי", "בר", "חמא", "ודאי:"]) ∧
    (referenceStatus i true ≠ referenceStatus i false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OriginalStateAndResidualSanctity
