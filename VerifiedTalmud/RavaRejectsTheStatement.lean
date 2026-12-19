import VerifiedTalmud.Catalog
/-! 42b:5. A person struck him. Rava does not hold it. -/
namespace Talmud.RavaRejectsTheStatement
open Catalog

def words : List String := ["אב\"א", "כשהכהו", "אדם", "ואי", "בעית", "אימא", "מימרא", "היא", "ומימרא", "לרבא", "לא", "סבירא", "ליה"]

abbrev holds3537 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אב\"א", "כשהכהו", "אדם"]) ∧
    (holds3537 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 5 = ["ומימרא", "לרבא", "לא", "סבירא", "ליה"]) ∧
    (holds3537 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaRejectsTheStatement
