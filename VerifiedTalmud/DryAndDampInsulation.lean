import VerifiedTalmud.Catalog
/-! 47b:8–9. For the nine items in this Mishnah, encode permission to insulate in the given setting. The first five remain excluded in both states. The four other materials are straw, grape residue, soft stuffing and grass. Any permitted choice among these nine is dry and belongs to the latter four. -/
namespace Talmud.DryAndDampInsulation
open Catalog

def paragraph8 : List String := ["מתני׳", "במה", "טומנין", "ובמה", "אין", "טומנין", "אין", "טומנין", "לא", "בגפת", "ולא", "בזבל", "לא", "במלח", "ולא", "בסיד", "ולא", "בחול", "בין", "לחין", "בין", "יבשין"]
def paragraph9 : List String := ["ולא", "בתבן", "ולא", "בזגין", "ולא", "במוכין", "ולא", "בעשבין", "בזמן", "שהן", "לחין", "אבל", "טומנין", "בהן", "כשהן", "יבשין:"]

def words : List String := paragraph8 ++ paragraph9
inductive Material where
  | pomace | manure | salt | lime | sand | straw | grapeResidue | wool | grass
  deriving DecidableEq
def allowed (wet : Bool) : Material → Bool
  | .pomace | .manure | .salt | .lime | .sand => false
  | _ => !wet

theorem textualCase (m : Material) :
    ((words.drop 6).take 16 = ["אין", "טומנין", "לא", "בגפת", "ולא", "בזבל", "לא", "במלח", "ולא", "בסיד", "ולא", "בחול", "בין", "לחין", "בין", "יבשין"]) ∧
    (allowed true m = allowed false m ↔ m = .pomace ∨ m = .manure ∨ m = .salt ∨ m = .lime ∨ m = .sand) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (wet : Bool) (m : Material) :
    ((words.drop 22).take 16 = ["ולא", "בתבן", "ולא", "בזגין", "ולא", "במוכין", "ולא", "בעשבין", "בזמן", "שהן", "לחין", "אבל", "טומנין", "בהן", "כשהן", "יבשין:"]) ∧
    (allowed wet m = true ↔ wet = false ∧ (m = .straw ∨ m = .grapeResidue ∨ m = .wool ∨ m = .grass)) := by
  refine ⟨by decide, ?_⟩
  cases wet <;> cases m <;> decide

end Talmud.DryAndDampInsulation
