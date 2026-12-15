import VerifiedTalmud.Catalog
/-! 50a:24. The two-word formula attributes the statement to Rava. The actual qualification opens 50b. Use the continuation at Berakhot 50b:1 as a stated premise. Inclusion in the original zimmun discharges an otherwise outstanding obligation. -/
namespace Talmud.RavasQualificationAtTheEndOfBerakhotFiftyA
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev teacher := «rava»
abbrev remains (eligible previouslyIncluded : Bool) := eligible && !previouslyIncluded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (teacher = «rava» ∧ words.drop 2 = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"]) ∧
    (remains e true ≠ remains e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavasQualificationAtTheEndOfBerakhotFiftyA
