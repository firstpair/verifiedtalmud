import VerifiedTalmud.Catalog
/-! 18b:3–5. Record pouring by someone other than a priest and absence of mixing as the respective explanations. Compare the rejected test of retaining either whole loaves or proper fragments with the stated acceptance of oversized fragments. -/
namespace Talmud.OmittedPouringAndOversizedPieces
open Catalog

def paragraph3 : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא", "לא", "יצק", "לא", "יצק", "כהן", "אלא", "זר", "לא", "בלל", "לא", "בלל", "כלל:"]
def paragraph4 : List String := ["או", "שפתת'", "פתים", "מרובות", "כשרה:", "השתא", "לא", "פתת", "כלל", "כשרה", "פתין", "מרובות", "מיבעיא", "מאי", "פתין", "מרובות", "שריבה", "בפתיתין"]
def paragraph5 : List String := ["ואיבעית", "אימא", "לעולם", "פתים", "מרובות", "ממש", "ומהו", "דתימא", "התם", "הוא", "דאיכא", "תורת", "חלות", "עליהן", "אבל", "הכא", "דלא", "תורת", "חלות", "איכא", "ולא", "תורת", "פתיתין", "איכא", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
inductive Actor where | priest | other | nobody deriving DecidableEq
abbrev performed (a : Actor) := a != .nobody
inductive Form where | whole | proper | oversized deriving DecidableEq
abbrev familiar (f : Form) := f != .oversized

theorem textualCase  :
    ((words.drop 6).take 12 = ["לא", "יצק", "לא", "יצק", "כהן", "אלא", "זר", "לא", "בלל", "לא", "בלל", "כלל:"]) ∧
    (performed .other = true ∧ performed .nobody = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 4 = ["לעולם", "פתים", "מרובות", "ממש"] ∧
     (words.drop 52).take 9 = ["דלא", "תורת", "חלות", "איכא", "ולא", "תורת", "פתיתין", "איכא", "קמ\"ל"]) ∧
    (familiar .whole = true ∧ familiar .proper = true ∧ familiar .oversized = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmittedPouringAndOversizedPieces
