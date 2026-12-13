import VerifiedTalmud.Catalog

/-!
Bava Batra 14b:12–15a:1, 15a:9–10. The sources of the psalms attributed
to David. The three sons of Korah are not named here. Give them distinct
positions without identifying them with other catalog entries. Interpret
the names in this discussion only. No global alias equivalence is asserted.
-/
namespace Talmud.Psalmists
open Catalog

inductive Contributor
  | named (p : Person)
  | son (father : Person) (index : Fin 3)
  deriving DecidableEq
open Contributor

/-- The seven individual names plus the three sons. -/
def roster (heman : Person) (father : Person) : List Contributor :=
  [named adam, named melchizedek, named abraham, named moses, named heman,
   named yedutun, named «asaph-son-of-berachiah»,
   son father 0, son father 1, son father 2]

def contributors (heman ethanReading : Person) : List Contributor :=
  (named ethanReading :: roster heman korach).eraseDups

def count (heman ethanReading : Person) := (contributors heman ethanReading).length

theorem ten_slots :
    (roster heyman korach).Nodup ∧ (roster heyman korach).length = 10 := by decide

theorem individual_names (p : Person) :
    named p ∈ roster heyman korach ↔
      p ∈ [adam,melchizedek,abraham,moses,heyman,yedutun,«asaph-son-of-berachiah»] := by
  simp [roster]

theorem three_sons (i : Fin 3) (p heman : Person) :
    son p i ∈ roster heman korach ↔ p = korach := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [roster]

def ethanReading (p : Person) := if p = rav then abraham else ethan

theorem additional_name :
    count heyman ethan = 11 ∧ count heyman (ethanReading rav) = 10 := by decide

theorem if_single_heman :
    count moses (ethanReading rav) = 9 ∧ count heyman (ethanReading rav) = 10 := by decide

def asHeman (distinct : Bool) := if distinct then heyman else moses
def asEthan (alias : Bool) := if alias then abraham else ethan

theorem balanced (distinct alias : Bool) :
    count (asHeman distinct) (asEthan alias) = 10 ↔ distinct = alias := by
  cases distinct <;> cases alias <;> decide

theorem rav_requires_distinction (distinct : Bool) :
    count (asHeman distinct) (ethanReading rav) = 10 ↔ asHeman distinct ≠ moses := by
  cases distinct <;> decide

theorem same_count_different_people :
    count heyman abraham = count moses ethan ∧
    named heyman ∈ contributors heyman abraham ∧
    named heyman ∉ contributors moses ethan ∧
    named ethan ∈ contributors moses ethan ∧
    named ethan ∉ contributors heyman abraham := by decide

end Talmud.Psalmists
