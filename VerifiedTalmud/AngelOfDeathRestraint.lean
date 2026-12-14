import VerifiedTalmud.Catalog
/-! 20b:7. The flag records concern for the dignity of people. The statement is counterfactual. The suggested reconciliation concerns the drop, which is not modeled. -/
namespace Talmud.AngelOfDeathRestraint
open Catalog

def words : List String := ["אמר", "מר", "ממנה", "מת", "נימא", "פליגא", "דאבוה", "דשמואל", "דאמר", "אבוה", "דשמואל", "אמר", "לי", "מלאך", "המות", "אי", "לא", "דחיישנא", "ליקרא", "דברייתא", "הוה", "פרענא", "בית", "השחיטה", "כבהמה", "דלמא", "ההיא", "טיפה", "מחתכה", "להו", "לסימנין"]

abbrev cuts (concern : Bool) := !concern

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 6).take 2 = ["דאבוה", "דשמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 15).take 10 = ["אי", "לא", "דחיישנא", "ליקרא", "דברייתא", "הוה", "פרענא", "בית", "השחיטה", "כבהמה"]) ∧
    (cuts c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 25).take 6 = ["דלמא", "ההיא", "טיפה", "מחתכה", "להו", "לסימנין"]) ∧
    (cuts true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AngelOfDeathRestraint
