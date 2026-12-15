import VerifiedTalmud.Catalog
/-! 9a:14. The first coordinate records plural divine speech. Compare the received wording with the reported singular rendering. The second coordinate records the explicit social setting in the reported translation. This changes the setting independently of the Babel change in number. -/
namespace Talmud.TwoChangesInTheGenesisRenderings
open Catalog

def words : List String := ["הבה", "ארדה", "ואבלה", "שם", "שפתם", "(בראשית", "יא,", "ז)", "ותצחק", "שרה", "בקרוביה", "(בראשית", "יח,", "יב)"]

inductive Passage where | babel | laughter deriving DecidableEq
open Passage
abbrev features (revised : Bool) (p : Passage) := match p with | babel => (!revised,false) | laughter => (false,revised)

def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 9).take 1 = ["שרה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «sarah» = true ∧
     (words.drop 0).take 8 = ["הבה", "ארדה", "ואבלה", "שם", "שפתם", "(בראשית", "יא,", "ז)"]) ∧
    ((features r babel).1 = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «sarah» = true ∧
     (words.drop 8).take 6 = ["ותצחק", "שרה", "בקרוביה", "(בראשית", "יח,", "יב)"]) ∧
    ((features r laughter).2 = true ↔ r = true ∧ (features r babel).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoChangesInTheGenesisRenderings
