import VerifiedTalmud.Catalog
/-! 76b:8–10. Hold the overnight delay fixed. Time sufficient for sprinkling is the distinction in the two susceptibility cases. Abstract the shared form of the sprinkling inference and the introduction to Rabbi Shimon’s redemption teaching. Actual performance remains a separate fact. -/
namespace Talmud.OpportunityBeforeNightfall
open Catalog

def paragraph8 : List String := ["קודם", "שנראה", "לזריקה", "לן", "מאי", "היא", "דלא", "הויא", "שהות", "ביום", "למזרקיה", "דשחטיה", "סמוך", "לשקיעת", "החמה", "ואינו", "מטמא", "טומאת", "אוכלין"]
def paragraph9 : List String := ["לאחר", "שנראה", "לזריקה", "לן", "דהויא", "שהות", "ביום", "למזרקיה", "מטמא", "טומאת", "אוכלין", "אלמא", "כל", "העומד", "לזרוק", "כזרוק", "דמי"]
def paragraph10 : List String := ["וכל", "העומד", "לפדות", "כפדוי", "דמי", "דתניא", "רבי", "שמעון", "אומר"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev ready (left need : Nat) := need ≤ left
abbrev treated (done possible : Bool) := done || possible

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 42).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (t n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 5 = ["דלא", "הויא", "שהות", "ביום", "למזרקיה"] ∧
     (words.drop 19).take 11 = ["לאחר", "שנראה", "לזריקה", "לן", "דהויא", "שהות", "ביום", "למזרקיה", "מטמא", "טומאת", "אוכלין"]) ∧
    ((¬ ready t n ∧ ready (t+1) n) ↔ n = t+1) := by
  refine ⟨by decide, ?_⟩
  unfold ready
  omega

theorem consequence (d p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 5 = ["כל", "העומד", "לזרוק", "כזרוק", "דמי"] ∧
     (words.drop 36).take 9 = ["וכל", "העומד", "לפדות", "כפדוי", "דמי", "דתניא", "רבי", "שמעון", "אומר"]) ∧
    (treated d p ≠ d ↔ d = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.OpportunityBeforeNightfall
