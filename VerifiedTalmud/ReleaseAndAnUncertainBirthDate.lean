import VerifiedTalmud.Catalog
/-! 35b:1–5. Take the two permissions regarding relatives in their stated order and then disqualification from the priesthood. In this mishna the first two coincide and the last is opposite. After marriage record permission to remain and codes for no offering, the ordinary offering, and a suspensive guilt offering. In the nine-versus-seven-month doubt the parties separate, while the child remains legitimate. -/
namespace Talmud.ReleaseAndAnUncertainBirthDate
open Catalog

def paragraph1 : List String := ["מתני׳", "החולץ", "ליבמתו", "ונמצאת", "מעוברת", "וילדה", "בזמן", "שהולד", "של", "קיימא", "הוא", "מותר", "בקרובותיה", "והיא", "מותרת", "בקרוביו", "ולא", "פסלה", "מן", "הכהונה"]
def paragraph2 : List String := ["אין", "הולד", "של", "קיימא", "הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו", "ופסלה", "מן", "הכהונה"]
def paragraph3 : List String := ["הכונס", "את", "יבמתו", "ונמצאת", "מעוברת", "וילדה", "בזמן", "שהולד", "של", "קיימא", "יוציא", "וחייבין", "בקרבן"]
def paragraph4 : List String := ["ואם", "אין", "ולד", "של", "קיימא", "יקיים"]
def paragraph5 : List String := ["ספק", "בן", "תשעה", "לראשון", "ספק", "בן", "שבעה", "לאחרון", "יוציא", "והולד", "כשר", "וחייבין", "באשם", "תלוי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
inductive Birth where
  | survives | fails | uncertainFather
  deriving DecidableEq
def afterRelease (survives : Bool) := (survives, survives, !survives)
def afterMarriage : Birth → Bool × Nat
  | .survives => (false, 1)
  | .fails => (true, 0)
  | .uncertainFather => (false, 2)

theorem textualCase (v : Bool) :
    ((words.drop 6).take 4 = ["בזמן", "שהולד", "של", "קיימא"] ∧
     (words.drop 16).take 4 = ["ולא", "פסלה", "מן", "הכהונה"] ∧
     (words.drop 20).take 4 = ["אין", "הולד", "של", "קיימא"] ∧
     (words.drop 30).take 3 = ["ופסלה", "מן", "הכהונה"]) ∧
    ((afterRelease v).1 = (afterRelease v).2.1 ∧ (afterRelease v).1 ≠ (afterRelease v).2.2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Birth) :
    ((words.drop 33).take 3 = ["הכונס", "את", "יבמתו"] ∧
     (words.drop 43).take 3 = ["יוציא", "וחייבין", "בקרבן"] ∧
     (words.drop 46).take 6 = ["ואם", "אין", "ולד", "של", "קיימא", "יקיים"] ∧
     (words.drop 52).take 8 = ["ספק", "בן", "תשעה", "לראשון", "ספק", "בן", "שבעה", "לאחרון"] ∧
     (words.drop 64).take 2 = ["באשם", "תלוי:"]) ∧
    (((afterMarriage b).1 = true ↔ (afterMarriage b).2 = 0) ∧ ((afterMarriage b).2 = 2 ↔ b = .uncertainFather)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ReleaseAndAnUncertainBirthDate
