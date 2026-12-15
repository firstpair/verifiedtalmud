import VerifiedTalmud.Catalog
/-! 24b:6. First Samuel is the citation. Treat the provisional edict as an independent ground for this occurrence. Test whether the reported action is compatible with both hypotheses once an exception is available. -/
namespace Talmud.TheCattleOfTheArkAsAnExceptionalCase
open Catalog

def words : List String := ["מיתיבי", "(שמואל", "א", "ו,", "יד)", "ואת", "הפרות", "העלו", "עולה", "לה'", "הוראת", "שעה", "היתה"]

abbrev citation := «samuel-(prophet)»
abbrev compatible (ordinary exceptionGranted : Bool) := ordinary || exceptionGranted

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 1).take 1 = ["(שמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 0).take 10 = ["מיתיבי", "(שמואל", "א", "ו,", "יד)", "ואת", "הפרות", "העלו", "עולה", "לה'"] ∧
     (words.drop 10).take 3 = ["הוראת", "שעה", "היתה"]) ∧
    (citation = «samuel-(prophet)» ∧ compatible false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 5).take 8 = ["ואת", "הפרות", "העלו", "עולה", "לה'", "הוראת", "שעה", "היתה"]) ∧
    (compatible true e = compatible false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheCattleOfTheArkAsAnExceptionalCase
