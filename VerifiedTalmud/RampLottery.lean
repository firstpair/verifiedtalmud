import VerifiedTalmud.Catalog

/-!
SOURCE: Tamid 28a:5–10 with Yoma 22a:1–3,10 and 23a:5–8.
MODEL: Two interpretations of the first clause in Tamid. Distinguish a
lottery that resolves a tie from a standing requirement to draw lots.
The final counting model uses accepted displays only and a fixed order.
-/

namespace Talmud.RampLottery
open Catalog

/-- Zero is the old procedure. The first ordinance mandates a lottery.
    The second adds other tasks to the award. -/
def stage (teacher : Person) (period : Nat) (mandatory bundled : Bool) : Prop :=
  teacher = «rav-ashi» ∧ period ≤ 2 ∧
    (mandatory = true ↔ period ≥ 1) ∧ (bundled = true ↔ period = 2)

theorem intermediate (period : Nat) :
    stage «rav-ashi» period true false ↔ period = 1 := by
  simp [stage]
  omega

theorem oneWay (period : Nat) (must more : Bool)
    (h : stage «rav-ashi» period must more) (hb : more = true) :
    must = true ∧ period = 2 := by
  have he := h.2.2.2.mp hb
  exact ⟨h.2.2.1.mpr (by omega), he⟩

/-- On Abaye's reading only the second clause necessarily follows the
    change. On Rava's reading both clauses do. -/
abbrev mandatory (reader : Person) (second : Bool) : Prop :=
  (reader = «abaye» ∧ second = true) ∨ reader = «rava»

abbrev draw (reader : Person) (second tie : Bool) : Prop :=
  mandatory reader second ∨ tie = true

theorem distinguish (second tie : Bool) :
    (draw «rava» second tie ∧ ¬ draw «abaye» second tie) ↔
    second = false ∧ tie = false := by
  cases second <;> cases tie <;> decide

theorem uninformative (second tie : Bool) :
    (draw «abaye» second tie ↔ draw «rava» second tie) ↔
    second = true ∨ tie = true := by
  cases second <;> cases tie <;> decide

theorem interpretationRange (p : Nat) (m b : Bool)
    (h : stage «rav-ashi» p m b) :
    ((mandatory «abaye» false ↔ m = true) ↔ p = 0) ∧
    ((mandatory «rava» false ↔ m = true) ↔ p = 1 ∨ p = 2) := by
  have hm := h.2.2.1
  have hp := h.2.1
  simp [mandatory, «abaye», «rava», hm]
  omega

/-- One finger per entrant, with some doubles among those allowed two. -/
def tally (teacher : Person) (singleOnly flexible doubles visible counted : Nat) : Prop :=
  teacher = «rav-chisda» ∧ doubles ≤ flexible ∧
  visible = singleOnly + (flexible - doubles) + 2*doubles ∧
  counted = singleOnly + (flexible - doubles) + doubles

theorem extraDigits (x y d v n : Nat) (h : tally «rav-chisda» x y d v n) :
    n = x+y ∧ v = n+d ∧ (v = n ↔ d = 0) := by
  unfold tally at h
  omega

theorem sameWinner (x y d e v w n k count : Nat)
    (h : tally «rav-chisda» x y d v n) (g : tally «rav-chisda» x y e w k)
    (hn : 0 < x+y) :
    count % n = count % k ∧ count % n < x+y := by
  rw [(extraDigits _ _ _ _ _ h).1, (extraDigits _ _ _ _ _ g).1]
  exact ⟨rfl, Nat.mod_lt _ hn⟩

theorem ambiguousDisplay (n : Nat) (hn : 0 < n) :
    tally «rav-chisda» (2*n) 0 0 (2*n) (2*n) ∧
    tally «rav-chisda» 0 n n (2*n) n ∧ n ≠ 2*n := by
  simp [tally]
  omega

end Talmud.RampLottery
