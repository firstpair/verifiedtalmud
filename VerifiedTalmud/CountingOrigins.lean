import VerifiedTalmud.Catalog

namespace Talmud.CountingOrigins
open Catalog

/- SOURCE: Jerusalem Niddah 3:4:5. Judah's question to Eleazar about
a two-day event and Mattaniah's qualification. MODELING: Encode the
two ritual counting origins as numbers in the same unit. In the
question the dates are consecutive. If a birth accompanies the event
its recorded time supplies both origins. No medical inference. -/

structure Origins where
  pure : Nat
  impure : Nat

def reply (asker source : Person) (d : Nat) (o : Origins) :=
  asker = «rav-yehudah-b-yechezkel» ∧ source = «rabbi-elazar-b-pedat» ∧
  o.pure = d ∧ o.impure = d+1

def qualified (p : Person) (d : Nat) (birth : Option Nat) (o : Origins) :=
  p = «rebbi-mattaniah» ∧ match birth with
  | none => reply «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» d o
  | some b => o.pure = b ∧ o.impure = b

theorem separate (d : Nat) (o : Origins)
    (h : reply «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» d o) :
    ¬ ∃ common, o.pure = common ∧ o.impure = common := by
  unfold reply at h
  rintro ⟨_,_,_⟩
  omega

theorem recover (d : Nat) (o : Origins) (b : Option Nat)
    (h : qualified «rebbi-mattaniah» d b o) :
    (o.pure = o.impure ↔ b.isSome) ∧ (o.impure = o.pure+1 ↔ b = none) := by
  cases b <;> simp [qualified, reply] at * <;> omega

theorem uniqueRecord (a d : Nat) (x y : Option Nat) (o : Origins)
    (h : qualified «rebbi-mattaniah» d x o)
    (k : qualified «rebbi-mattaniah» a y o) : x = y ∧ (x = none → a = d) := by
  cases x <;> cases y <;> simp [qualified,reply] at * <;> omega

theorem deadlines (d u v : Nat) (o : Origins)
    (h : reply «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» d o) :
    o.pure + u = o.impure + v ↔ u = v + 1 := by
  unfold reply at h
  omega

theorem changedOrigin (d b : Nat) (o q : Origins)
    (before : reply «rav-yehudah-b-yechezkel» «rabbi-elazar-b-pedat» d o)
    (after : qualified «rebbi-mattaniah» d (some b) q) :
    (o.pure ≠ q.pure ∨ o.impure ≠ q.impure) ∧
    ((o.pure = q.pure ∨ o.impure = q.impure) ↔ b = d ∨ b = d+1) := by
  simp [reply,qualified] at *
  omega

end Talmud.CountingOrigins
