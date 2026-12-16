import VerifiedTalmud.Catalog
/-! 35a:9–10. Compare the listed colors and the red exception under discussion. Black passes both tests. Green and white pass only on the inner side. Occasional reversal can expose the inside. Red is excluded on either side, so turning the strap cannot make that color acceptable. -/
namespace Talmud.TefillinStrapsAndOccasionalReversal
open Catalog

def paragraph9 : List String := ["קתני", "מיהא", "בין", "ירוקות", "בין", "שחורות", "ובין", "לבנות", "לא", "קשיא", "כאן", "מבפנים", "כאן", "מבחוץ"]
def paragraph10 : List String := ["אי", "מבפנים", "מאי", "גנאי", "ודבר", "אחר", "איכא", "זימנין", "דמתהפכין", "ליה"]

def words : List String := paragraph9 ++ paragraph10
inductive Color178 where | green | black | white | red deriving DecidableEq
abbrev strap178 (inside : Bool) (c : Color178) := if inside then c != .red else c == .black

theorem textualCase (c : Color178) :
    ((words.drop 2).take 6 = ["בין", "ירוקות", "בין", "שחורות", "ובין", "לבנות"] ∧
     (words.drop 10).take 4 = ["כאן", "מבפנים", "כאן", "מבחוץ"]) ∧
    (strap178 true c ≠ strap178 false c ↔ c = .green ∨ c = .white) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    ((words.drop 14).take 7 = ["אי", "מבפנים", "מאי", "גנאי", "ודבר", "אחר", "איכא"] ∧
     (words.drop 21).take 3 = ["זימנין", "דמתהפכין", "ליה"]) ∧
    (strap178 i .red = false ∧ strap178 (!i) .red = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TefillinStrapsAndOccasionalReversal
