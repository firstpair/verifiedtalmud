import VerifiedTalmud.Catalog
/-! 47b:12. Two lenders, one borrower and two notes is the mishna’s own case, so it is settled. That case is left unresolved (teiku), so it does not count as settled. -/
namespace Talmud.TwoBorrowersOneLenderUnresolved
open Catalog

def words : List String := ["שני", "מלוין", "ולוה", "אחד", "ושני", "שטרות", "היינו", "מתניתין", "ב'", "לווין", "ומלוה", "אחד", "ושני", "שטרות", "מאי", "תיקו"]

abbrev settled (lenders borrowers : Nat) : Bool := lenders == 2 && borrowers == 1

theorem textualCase  :
    ((words.drop 0).take 8 = ["שני", "מלוין", "ולוה", "אחד", "ושני", "שטרות", "היינו", "מתניתין"]) ∧
    (settled 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["ומלוה", "אחד", "ושני", "שטרות", "מאי", "תיקו"]) ∧
    (settled 1 2 = false ∧ settled 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBorrowersOneLenderUnresolved
