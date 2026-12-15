import VerifiedTalmud.Catalog
/-! 5b:4–5. Under Ravina’s reading the example of bringing in requires extending the heading beyond its narrow meaning. True selects Rava’s reading of domains. This concerns terminology alone. -/
namespace Talmud.TwoHeadingsForTheShabbatTransfers
open Catalog

def paragraph4 : List String := ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "שבת", "שתים", "שהן", "ארבע", "בפנים", "ושתים", "שהן", "ארבע", "בחוץ", "וקא", "מפרש", "הכנסה", "שמע", "מינה"]
def paragraph5 : List String := ["רבא", "אמר", "רשויות", "קתני", "רשויות", "שבת", "שתים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev requiresBroadSense (domains includesInward : Bool) := !domains && includesInward

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דקתני", "יציאות", "שבת"] ∧
     (words.drop 16).take 5 = ["וקא", "מפרש", "הכנסה", "שמע", "מינה"]) ∧
    (requiresBroadSense false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["וקא", "מפרש", "הכנסה", "שמע", "מינה"] ∧
     (words.drop 21).take 7 = ["רבא", "אמר", "רשויות", "קתני", "רשויות", "שבת", "שתים:"]) ∧
    (requiresBroadSense d true = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoHeadingsForTheShabbatTransfers
