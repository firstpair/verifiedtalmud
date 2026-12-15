import VerifiedTalmud.Catalog
/-! 24b:7–8. Use the aligned explanation of Rabbi Yehuda’s two witnesses and the Rabbis’ one. Count otherwise admissible witnesses. The signer contributes zero independent witnesses to his own status. Leave the larger documentary question open. -/
namespace Talmud.TerumaAndTheWitnessWhoDescribesHimself
open Catalog

def paragraph7 : List String := ["ואיבעית", "אימא", "ר'", "יהודה", "ורבנן", "במעלין", "מתרומה", "ליוחסין", "קמיפלגי"]
def paragraph8 : List String := ["איבעיא", "להו", "מהו", "להעלות", "משטרות", "ליוחסין", "היכי", "דמי", "אילימא", "דכתיב", "ביה", "אני", "פלוני", "כהן", "חתמתי", "עד", "מאן", "קא", "מסהיד", "עילויה"]

def words : List String := paragraph7 ++ paragraph8
abbrev enough (elevate : Bool) (independent : Nat) := (if elevate then 2 else 1) ≤ independent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 7 = ["ר'", "יהודה", "ורבנן", "במעלין", "מתרומה", "ליוחסין", "קמיפלגי"]) ∧
    ((enough false n ∧ ¬ enough true n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [enough] <;> omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 9 = ["אני", "פלוני", "כהן", "חתמתי", "עד", "מאן", "קא", "מסהיד", "עילויה"]) ∧
    (¬ enough e 0) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TerumaAndTheWitnessWhoDescribesHimself
