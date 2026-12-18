import VerifiedTalmud.Catalog
import VerifiedTalmud.DuplicateContract
/-! 19b:16–18. In the proposed objection use distinct ordered dates. Writing precedes sale and sale precedes delivery. The time units need only be discrete. The answer crosses to 20a:1–2. Rava invokes effective forgiveness. Abaye proposes possession instead. Within those replies, the duplicate concern removes the force of possession. -/
namespace Talmud.RavaAndTheReceiptDatedInNisan
open Catalog

def paragraph16 : List String := ["בזמן", "שהאשה", "מודה", "מיהת", "יחזיר", "לבעל", "וליחוש", "דלמא", "כתבה", "ליתן", "בניסן", "ולא", "נתנה", "עד", "תשרי", "ואזלה", "זבנתה", "לכתובה", "בטובת", "הנאה", "מניסן", "עד", "תשרי"]
def paragraph17 : List String := ["ומפיק", "ליה", "לשובר", "דכתיב", "בניסן", "ואתא", "למטרף", "לקוחות", "שלא", "כדין"]
def paragraph18 : List String := ["אמר", "רבא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev exposed1437 (written sold delivered : Nat) := written < sold ∧ sold < delivered
abbrev replies1437 := Talmud.DuplicateContract.explain

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (w s d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["כתבה", "ליתן", "בניסן", "ולא", "נתנה", "עד", "תשרי"] ∧
     (words.drop 23).take 10 = ["ומפיק", "ליה", "לשובר", "דכתיב", "בניסן", "ואתא", "למטרף", "לקוחות", "שלא", "כדין"]) ∧
    (exposed1437 w s d → w+2 ≤ d ∧ (s-w)+(d-s) = d-w) := by
  refine ⟨by decide, ?_⟩
  unfold exposed1437
  omega

theorem consequence (p : Person) (f h : Prop) (hp : replies1437 p True h True) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 2 = ["אמר", "רבא"]) ∧
    (replies1437 p f h True ↔ f) := by
  refine ⟨by decide, ?_⟩
  simp [replies1437,Talmud.DuplicateContract.explain] at hp ⊢
  simp [hp]

end Talmud.RavaAndTheReceiptDatedInNisan
