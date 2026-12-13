import VerifiedTalmud.Catalog
/-! 42a:2–3. Match Shmuel with a different authority on each of two independent questions. -/
namespace Talmud.ShmuelTwoIssues
open Catalog

def words : List String := ["בדבר", "שאין", "מתכוין", "סבר", "לה", "כרבי", "שמעון", "במלאכה", "שאינה", "צריכה", "לגופה", "סבר", "לה", "כרבי", "יהודה"]

inductive Issue where | unintended | purpose deriving DecidableEq
def follows (p : Person) (i : Issue) : Option Person :=
  if p = «shmuel-(amora)» then some (if i = .unintended then «shimon-bar-yochai» else «rabbi-yehudah-b-ilai») else none
theorem separate (i j : Issue) : follows «shmuel-(amora)» i = follows «shmuel-(amora)» j ↔ i = j := by
  cases i <;> cases j <;> decide
theorem alignment : follows «shmuel-(amora)» .unintended = some «shimon-bar-yochai» ∧ follows «shmuel-(amora)» .purpose = some «rabbi-yehudah-b-ilai» ∧
    words[6]? = some "שמעון" ∧ words[14]? = some "יהודה" := by decide
theorem cannotCombine (p : Person) :
    ¬ (follows «shmuel-(amora)» .purpose = some p ∧ follows «shmuel-(amora)» .unintended = some p) := by
  rintro ⟨x,y⟩
  have := (separate .purpose .unintended).mp (x.trans y.symm)
  contradiction

end Talmud.ShmuelTwoIssues
