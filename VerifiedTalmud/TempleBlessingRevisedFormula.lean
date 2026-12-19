import VerifiedTalmud.Catalog
/-! 54a:8. Count the Hebrew noun in the original Temple blessing ending. The revised wording uses the noun twice. This checks the change in wording alone. -/
namespace Talmud.TempleBlessingRevisedFormula
open Catalog

def words : List String := ["כל", "חותמי", "ברכות", "שבמקדש", "היו", "אומרים", "עד", "העולם", "משקלקלו", "הצדוקים", "ואמרו", "אין", "עולם", "אלא", "אחד", "התקינו", "שיהו", "אומרים", "מן", "העולם", "ועד", "העולם"]

def formula (revised : Bool) : List String :=
  if revised then ["מן","העולם","ועד","העולם"] else ["עד","העולם"]
def mentions (revised : Bool) := (formula revised).count "העולם"

theorem textualCase  :
    ((words.drop 4).take 4 = ["היו", "אומרים", "עד", "העולם"]) ∧
    (mentions false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (revised : Bool) :
    ((words.drop 10).take 5 = ["ואמרו", "אין", "עולם", "אלא", "אחד"] ∧
     (words.drop 15).take 7 = ["התקינו", "שיהו", "אומרים", "מן", "העולם", "ועד", "העולם"]) ∧
    (mentions revised = 2 ↔ revised = true) := by
  refine ⟨by decide, ?_⟩
  cases revised <;> decide

end Talmud.TempleBlessingRevisedFormula
