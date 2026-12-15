import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:3–4. Group the two priestly rites together. Slaughter does not require a priest, so the proposed reading cannot derive its northern location this way. Treat the repeated identification of the guilt offering as restoring the general comparison even beyond priestly rites. Leave Ravina’s generation open. -/
namespace Talmud.TheScopeOfRestoringTheGuiltOffering
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "אימא", "כי", "אהדריה", "קרא", "לגבי", "מתן", "דמים", "ואימורין", "דבעי", "כהונה", "אבל", "שחיטה", "דלא", "בעיא", "כהונה", "לא", "מיבעי", "צפון"]
def paragraph4 : List String := ["א\"כ", "נימא", "קרא", "כי", "כחטאת", "הוא", "מאי", "כחטאת", "האשם", "כשאר", "אשמות", "יהיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev restored (needsPriest unrestricted : Bool) := needsPriest || unrestricted

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 2).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 0).take 8 = ["אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא"] ∧
     (words.drop 13).take 5 = ["מתן", "דמים", "ואימורין", "דבעי", "כהונה"] ∧
     (words.drop 18).take 8 = ["אבל", "שחיטה", "דלא", "בעיא", "כהונה", "לא", "מיבעי", "צפון"]) ∧
    (restored true false = true ∧ restored false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 32).take 6 = ["מאי", "כחטאת", "האשם", "כשאר", "אשמות", "יהיה"]) ∧
    (restored p true ≠ restored p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheScopeOfRestoringTheGuiltOffering
