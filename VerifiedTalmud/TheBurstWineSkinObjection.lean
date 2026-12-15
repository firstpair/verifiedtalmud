import VerifiedTalmud.Catalog
/-! 37b:19–21. Assume the wine is drunk before the planned separation. Actual loss of the remainder prevents the plan, while the risk alone is a separate question. Vary the requirement while holding both visibility and eventual loss fixed. The last sentence continues on the following folio. -/
namespace Talmud.TheBurstWineSkinObjection
open Catalog

def paragraph19 : List String := ["ואב\"א", "כדקתני", "טעמא", "אמרו", "לו", "לר\"מ", "אי", "אתה", "מודה", "שמא", "יבקע", "הנוד", "ונמצא", "זה", "שותה", "טבלים", "למפרע", "אמר", "להן", "לכשיבקע"]
def paragraph20 : List String := ["ולמאי", "דסליק", "אדעתין", "מעיקרא", "דבעינן", "ראשית", "ששיריה", "ניכרין", "מאי", "קאמרי", "ליה"]
def paragraph21 : List String := ["הכי", "קאמרי", "ליה", "לדידן", "בעינן", "ראשית", "ששיריה", "ניכרין", "לדידך"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev defect (needs visible bursts : Bool) := (needs && !visible) || bursts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (v b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 8 = ["שמא", "יבקע", "הנוד", "ונמצא", "זה", "שותה", "טבלים", "למפרע"] ∧
     (words.drop 17).take 3 = ["אמר", "להן", "לכשיבקע"]) ∧
    (defect false v b = b) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem consequence (v b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 34).take 5 = ["לדידן", "בעינן", "ראשית", "ששיריה", "ניכרין"]) ∧
    (defect true v b ≠ defect false v b ↔ v = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

end Talmud.TheBurstWineSkinObjection
