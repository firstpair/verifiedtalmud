import VerifiedTalmud.Catalog
/-! 15a:15. Use the twenty-three-member human panel as a premise. Abaye questions the derivation of the analogy itself. For any proposed common size, a different equal pair satisfies the bare comparison. This makes no claim that the alternative is legally admissible. -/
namespace Talmud.AbayeOxPanel
open Catalog

def words : List String := ["שור", "הנסקל", "בעשרים", "ושלשה:", "שנא'", "(שמות", "כא,", "כט)", "השור", "יסקל", "וגם", "בעליו", "יומת", "כמיתת", "הבעלים", "כך", "מיתת", "השור:", "א\"ל", "אביי", "לרבא", "ממאי", "דהאי", "וגם", "בעליו", "יומת", "לכמיתת", "בעלים", "כך", "מיתת", "השור", "הוא", "דאתא"]

def parallelPanel (owner ox : Nat) := owner = ox

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["לרבא"]) else
  false

theorem textualCase (owner ox : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["שור", "הנסקל", "בעשרים", "ושלשה:"] ∧
     (words.drop 13).take 5 = ["כמיתת", "הבעלים", "כך", "מיתת", "השור:"]) ∧
    (owner = 23 → (parallelPanel owner ox ↔ ox = 23)) := by
  refine ⟨by decide, ?_⟩
  unfold parallelPanel
  omega

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 3 = ["אביי", "לרבא", "ממאי"] ∧
     (words.drop 26).take 5 = ["לכמיתת", "בעלים", "כך", "מיתת", "השור"]) ∧
    (parallelPanel (n+1) (n+1) ∧ n+1 ≠ n) := by
  refine ⟨by decide, ?_⟩
  unfold parallelPanel
  omega

end Talmud.AbayeOxPanel
