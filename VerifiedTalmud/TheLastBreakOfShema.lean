import VerifiedTalmud.Catalog
/-! 14a:20. The aligned expansion identifies Rabbi Yehuda as the dissenter. Hold the other conditions for interruption fixed. Rabbi Yehuda protects the transition to the following blessing even where an ordinary break permits interruption. -/
namespace Talmud.TheLastBreakOfShema
open Catalog

def words : List String := ["אלו", "הן", "בין", "הפרקים", "וכו':"]

abbrev break562 (yehuda otherwiseAllowed : Bool) := otherwiseAllowed && !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["בין", "הפרקים"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אלו", "הן", "בין", "הפרקים", "וכו':"]) ∧
    (break562 false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אלו", "הן", "בין", "הפרקים", "וכו':"]) ∧
    (break562 false p ≠ break562 true p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheLastBreakOfShema
