import VerifiedTalmud.Catalog
/-! 5:4:1–4. Distinguish the number of acts from the number of numerals spoken. Compare the normal order with the objection “seven and one”. Model a stand as a single slot, keeping one bowl in hand as needed. -/
namespace Talmud.SprinklingOrder
open Catalog

def words (reverse : Bool) (n : Nat) :=
  if reverse then [n,1] else [1,n]

theorem unambiguous {a b : Nat} {x y : Bool} (h : words x a = words y b) : a = b := by
  cases x <;> cases y <;> simp [words] at h <;> omega

def finishes (teacher : Person) (reverse : Bool) :=
  teacher = «rav-zera» ∧ (words reverse 7).getLast? = some 7

theorem ending (r : Bool) : finishes «rav-zera» r ↔ r = false := by
  cases r <;> unfold finishes words <;> decide

def space (authority : Person) (bowls held : Nat) :=
  authority = «rabbi-yehudah-b-ilai» ∧ held ≤ bowls ∧ bowls-held ≤ 1

theorem exchange (held : Nat) (oneHand : held ≤ 1) :
    space «rabbi-yehudah-b-ilai» 2 held ↔ held = 1 := by
  simp [space]
  omega

def validContact (p : Person) (touch : Prop) := (p = «rav-zera» ∧ touch) ∨ p = «rabbi-shmuel-b-yitzhak»

theorem dispute (touch : Prop) : (validContact «rav-zera» touch ↔ validContact «rabbi-shmuel-b-yitzhak» touch) ↔ touch := by
  simp [validContact,show «rav-zera» ≠ «rabbi-shmuel-b-yitzhak» by decide]

end Talmud.SprinklingOrder
