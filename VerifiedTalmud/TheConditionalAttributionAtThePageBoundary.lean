import VerifiedTalmud.Catalog
/-! 34a:19. The paragraph ends before the consequence. Keep Abaye’s speech distinct from the view he attributes to Yehudah. Model only the participants explicitly named on this side of the page, leaving the conditional conclusion open. -/
namespace Talmud.TheConditionalAttributionAtThePageBoundary
open Catalog

def words : List String := ["א\"ל", "אביי", "אם", "כן", "מצינו", "לרבי", "יהודה"]

inductive Role where | speaker | cited deriving DecidableEq
abbrev person (role : Role) := match role with | .speaker => «abaye» | .cited => «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 2 = ["א\"ל", "אביי"] ∧
     (words.drop 4).take 3 = ["מצינו", "לרבי", "יהודה"]) ∧
    (person .speaker = «abaye» ∧ person .cited = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Role) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["אביי", "אם", "כן", "מצינו", "לרבי", "יהודה"]) ∧
    (person a = person b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheConditionalAttributionAtThePageBoundary
