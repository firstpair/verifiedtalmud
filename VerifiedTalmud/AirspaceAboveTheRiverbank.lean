import VerifiedTalmud.Catalog
/-! 78b:19–20. Fix passage through the four cubits without actual possession. Test acquisition by this route alone. Assume the document was destined for loss from the outset, as the reply proposes. -/
namespace Talmud.AirspaceAboveTheRiverbank
open Catalog

def paragraph19 : List String := ["ותיגרש", "מאוירא", "דארבע", "אמות", "תפשוט", "דבעי", "רבי", "אלעזר", "ארבע", "אמות", "שאמרו", "יש", "להן", "אויר", "או", "אין", "להן", "אויר", "תפשוט", "דאין", "להן", "אויר"]
def paragraph20 : List String := ["הכא", "במאי", "עסקינן", "בעומדת", "על", "גב", "הנהר", "דמעיקרא", "לאיבוד", "קאי:"]

def words : List String := paragraph19 ++ paragraph20
abbrev acquired (airspace doomed : Bool) := airspace && !doomed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 14 = ["ארבע", "אמות", "שאמרו", "יש", "להן", "אויר", "או", "אין", "להן", "אויר", "תפשוט", "דאין", "להן", "אויר"]) ∧
    (acquired true d ≠ acquired false d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 7 = ["בעומדת", "על", "גב", "הנהר", "דמעיקרא", "לאיבוד", "קאי:"]) ∧
    (acquired a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AirspaceAboveTheRiverbank
