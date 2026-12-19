import VerifiedTalmud.Catalog
/-! 70a:16. The baraita applies the same term to sitting and being underneath. This is a classification of the text’s vocabulary. The standing case alone uses avit. The proof makes no prediction about health. -/
namespace Talmud.ThreePosturesReportedTerms
open Catalog

def words : List String := ["תנו", "רבנן", "המשמש", "מטתו", "מעומד", "אוחזתו", "עוית", "מיושב", "אוחזתו", "דלריא", "היא", "מלמעלה", "והוא", "מלמטה", "אוחזתו", "דלריא"]

inductive Position where
  | seated | below | standing
  deriving DecidableEq
def usesDalarya : Position → Bool
  | .seated | .below => true
  | _ => false

theorem textualCase (x : Position) :
    ((words.drop 7).take 9 = ["מיושב", "אוחזתו", "דלריא", "היא", "מלמעלה", "והוא", "מלמטה", "אוחזתו", "דלריא"]) ∧
    (usesDalarya x = true ↔ x = .seated ∨ x = .below) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [usesDalarya]

theorem consequence (x : Position) :
    ((words.drop 4).take 3 = ["מעומד", "אוחזתו", "עוית"]) ∧
    (usesDalarya x = false ↔ x = .standing) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [usesDalarya]

end Talmud.ThreePosturesReportedTerms
