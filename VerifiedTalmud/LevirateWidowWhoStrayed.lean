import VerifiedTalmud.Catalog
/-! 92b:6. The first flag marks a woman awaiting levirate marriage, the second licentious relations. The Sage cited, Rav Hamnuna, is left unnamed: the catalog has two indistinct entries. It refers to licentious relations, which forbid her to the yavam. -/
namespace Talmud.LevirateWidowWhoStrayed
open Catalog

def words : List String := ["ואיבעית", "אימא", "מאי", "נשואין", "יש", "בה", "בזנות", "כדרב", "המנונא", "דא\"ר", "המנונא", "שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]

abbrev forbiddenToYavam (awaitingYavam strayed : Bool) : Bool := awaitingYavam && strayed

theorem textualCase (s : Bool) :
    ((words.drop 11).take 5 = ["שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]) ∧
    (forbiddenToYavam true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 2).take 5 = ["מאי", "נשואין", "יש", "בה", "בזנות"]) ∧
    (forbiddenToYavam true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateWidowWhoStrayed
