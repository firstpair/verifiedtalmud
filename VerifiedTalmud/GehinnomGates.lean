import VerifiedTalmud.Catalog
/-! 19a:15. SOURCE possible identification of the valley entrance with the Jerusalem one, after the list of three in paragraphs 12–14. MODELING no other repetitions. -/
namespace Talmud.GehinnomGates
open Catalog

inductive Gate where
  | desert
  | sea
  | city
  | valley
  deriving DecidableEq

def tally (same : Prop) [Decidable same] : List Gate :=
  [.desert,.sea,.city] ++ if same then [] else [.valley]

def fits (t : Person) (count : Nat) := t = «rebbi-jeremiah-b-eleazar» ∧ count = 3

theorem reconcile (s : Prop) [Decidable s] : fits «rebbi-jeremiah-b-eleazar» (tally s).length ↔ s := by
  by_cases h : s <;> simp [fits,tally,h]

theorem retains (s : Prop) [Decidable s] (i : Gate) :
    i ∈ tally s ↔ i = .desert ∨ i = .sea ∨ i = .city ∨ (i = .valley ∧ ¬ s) := by
  by_cases h : s <;> simp [tally,h]

end Talmud.GehinnomGates
