import VerifiedTalmud.Catalog
/-! 72b:9–11. Five people pooled their eruv and carry one to the other place. On that version each of the five groups needs its own. -/
namespace Talmud.FiveWhoCollectedTheirEruv
open Catalog

def paragraph9 : List String := ["כמאן", "אזלא", "הא", "דתניא", "חמשה", "שגבו", "את", "עירובן", "כשמוליכין", "את", "עירובן", "למקום", "אחר", "עירוב", "אחד", "לכולן", "כמאן", "כבית", "הלל"]
def paragraph10 : List String := ["ואיכא", "דאמרי", "במה", "דברים", "אמורים", "כשהיה", "עירוב", "בא", "אצלן", "אבל", "אם", "היו", "מוליכין", "את", "עירובן", "למקום", "אחר", "דברי", "הכל", "צריכין", "עירוב", "לכל", "חבורה", "וחבורה"]
def paragraph11 : List String := ["כמאן", "אזלא", "הא", "דתניא", "חמשה", "שגבו", "את", "עירובן", "כשמוליכין", "את", "עירובן", "למקום", "אחר", "עירוב", "אחד", "לכולן", "כמאן", "דלא", "כחד:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11


theorem textualCase (g e : Nat) :
    ((words.drop 4).take 4 = ["חמשה", "שגבו", "את", "עירובן"] ∧
     (words.drop 13).take 3 = ["עירוב", "אחד", "לכולן"]) ∧
    (g = 5 → e = 1 → e < g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g e : Nat) :
    ((words.drop 36).take 7 = ["דברי", "הכל", "צריכין", "עירוב", "לכל", "חבורה", "וחבורה"]) ∧
    (g = 5 → e = g → e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveWhoCollectedTheirEruv
