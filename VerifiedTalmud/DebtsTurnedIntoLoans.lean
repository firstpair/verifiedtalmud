import VerifiedTalmud.Catalog
/-! 18a:12. The first flag marks payments turned into a loan, the second the Sabbatical Year. Only once they are turned into a loan does the year cancel them, as Shmuel holds. The first flag marks that the parties stood in court, the second a written judgment. They become a loan from the time they stand in court. -/
namespace Talmud.DebtsTurnedIntoLoans
open Catalog

def words : List String := ["תניא", "כוותיה", "דשמואל", "אונס", "וקנס", "ופיתוי", "וכתובת", "אשה", "שזקפן", "במלוה", "משמטין", "ואם", "לאו", "אין", "משמטין", "מאימתי", "נזקפים", "במלוה", "משעת", "העמדה", "בדין"]

abbrev cancelled (convertedToLoan sabbatical : Bool) : Bool := convertedToLoan && sabbatical
abbrev convertedAt (courtStage judgmentWritten : Bool) : Bool := courtStage || judgmentWritten

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["דשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 7 = ["שזקפן", "במלוה", "משמטין", "ואם", "לאו", "אין", "משמטין"]) ∧
    (cancelled true true = true ∧ cancelled false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 3 = ["משעת", "העמדה", "בדין"]) ∧
    (convertedAt true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtsTurnedIntoLoans
