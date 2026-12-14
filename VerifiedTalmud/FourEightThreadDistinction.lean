import VerifiedTalmud.Catalog
/-! 41b:4. Restrict the count to the two examples given in the reply. Compare thread counts only, without inferring permission to transfer fringes. -/
namespace Talmud.FourEightThreadDistinction
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לא", "קשיא", "כאן", "בטלית", "בת", "ארבעה", "חוטין", "כאן", "בטלית", "בת", "שמונה", "חוטין"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 4).take 1 = ["יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 10 = ["כאן", "בטלית", "בת", "ארבעה", "חוטין", "כאן", "בטלית", "בת", "שמונה", "חוטין"]) ∧
    (n = 4 ∨ n = 8 → (n = 4 ↔ n ≠ 8)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "נחמן", "בר", "יצחק", "לא", "קשיא"]) ∧
    (a = 4 → b = 8 → b-a = a ∧ b = 2*a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourEightThreadDistinction
