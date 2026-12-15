import VerifiedTalmud.Catalog
/-! 80b:17. Count positions in the announced list without assuming a particular way of grouping later clauses. Assume the prefix already fits. Count subsequent entries individually. -/
namespace Talmud.TheNumberOfJoshuasConditions
open Catalog

def words : List String := ["ת\"ר", "עשרה", "תנאין", "התנה", "יהושע"]

abbrev openSlots (used : Nat) := 10 - used
abbrev fits (used added : Nat) := used + added ≤ 10

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 4).take 1 = ["יהושע"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 1).take 4 = ["עשרה", "תנאין", "התנה", "יהושע"]) ∧
    (n ≤ 10 → n + openSlots n = 10) := by
  refine ⟨by decide, ?_⟩
  unfold openSlots
  omega

theorem consequence (n k : Nat) :
    (inPassage «joshua» = true ∧
     (words.drop 1).take 4 = ["עשרה", "תנאין", "התנה", "יהושע"]) ∧
    (n ≤ 10 → (¬ fits n k ↔ openSlots n < k)) := by
  refine ⟨by decide, ?_⟩
  unfold fits openSlots
  omega

end Talmud.TheNumberOfJoshuasConditions
