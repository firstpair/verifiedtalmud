import VerifiedTalmud.Catalog
/-! 43b:14. Compare a mixture containing prohibited material with the unmixed case. Model only the inclusion proposed by this question. Use arbitrary whole units and the aligned gloss on any quantity. Inclusion alone determines no penalty. -/
namespace Talmud.EliezerAndTheInclusiveWord
open Catalog

def words : List String := ["כמאן", "כר\"א", "דדריש", "כל"]

abbrev included (broad mixed : Bool) := broad || !mixed
abbrev reaches (broad : Bool) (prohibited total : Nat) := 0 < prohibited ∧ prohibited ≤ total ∧ included broad (decide (prohibited < total)) = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["כר\"א"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["כמאן", "כר\"א", "דדריש", "כל"]) ∧
    (included true m ≠ included false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 2 = ["דדריש", "כל"]) ∧
    (reaches true 1 (n+1) ∧ ¬ reaches true 0 (n+1)) := by
  refine ⟨by decide, ?_⟩
  simp [reaches,included]

end Talmud.EliezerAndTheInclusiveWord
