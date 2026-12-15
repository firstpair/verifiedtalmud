import VerifiedTalmud.Catalog
/-! 31b:16. In reconciling Hiyya with Ulla, assign weight two only to the first witness already accepted before contradiction. Each opponent counts as one in this comparison. -/
namespace Talmud.SimultaneousContradictionAndPriorCredibility
open Catalog

def words : List String := ["לרבי", "חייא", "קשיא", "דעולא", "לא", "קשיא", "כאן", "בבת", "אחת", "כאן", "בזה", "אחר", "זה"]

abbrev firstWeight (simultaneous : Bool) : Nat := if simultaneous then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 2 = ["לרבי", "חייא"]) else
  if p = «ulla» then decide ((words.drop 3).take 1 = ["דעולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 0).take 4 = ["לרבי", "חייא", "קשיא", "דעולא"] ∧
     (words.drop 6).take 7 = ["כאן", "בבת", "אחת", "כאן", "בזה", "אחר", "זה"]) ∧
    (firstWeight s = 1 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 7 = ["כאן", "בבת", "אחת", "כאן", "בזה", "אחר", "זה"]) ∧
    (1 < firstWeight s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SimultaneousContradictionAndPriorCredibility
