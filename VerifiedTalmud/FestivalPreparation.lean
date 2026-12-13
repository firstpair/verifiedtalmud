import VerifiedTalmud.Catalog

namespace Talmud.FestivalPreparation
open Catalog

/- SOURCE: Jerusalem Beitzah 2:1:1,6. Separate the number
required from the classification of fish topped with egg.
The schools are collective. An extra dish is independently
countable under both accounts. -/
inductive School where | shammaiSchool | hillelSchool
  deriving DecidableEq
open School

inductive Dish where | single | fishEgg | acknowledgedPair
  deriving DecidableEq
open Dish

def number (via : Option Person) (s : School) (d : Dish) : Nat :=
  if d = single ∨ (via = some «rabbi-shimon-b-elazar» ∧ s = shammaiSchool ∧ d = fishEgg)
  then 1 else 2

def enough (via : Option Person) (s : School) (d : Dish) (extra : Nat) :=
  (via = none ∨ via = some «rabbi-shimon-b-elazar») ∧
  (if via = none ∧ s = hillelSchool then 1 else 2) ≤ number via s d + extra

theorem shift (s : School) (d : Dish) (n : Nat) :
    (enough none s d n ∧ ¬ enough (some «rabbi-shimon-b-elazar») s d n) ↔
      n = 0 ∧ ((s = shammaiSchool ∧ d = fishEgg) ∨ (s = hillelSchool ∧ d = single)) := by
  cases s <;> cases d <;> simp [enough,number] <;> omega

theorem stricter (s : School) (d : Dish) (n : Nat)
    (h : enough (some «rabbi-shimon-b-elazar») s d n) : enough none s d n := by
  cases s <;> cases d <;> simp [enough,number] at * <;> omega

theorem school_division (d : Dish) (n : Nat) :
    ((enough none hillelSchool d n ∧ ¬ enough none shammaiSchool d n) ↔
      d = single ∧ n = 0) ∧
    ((enough (some «rabbi-shimon-b-elazar») hillelSchool d n ∧
      ¬ enough (some «rabbi-shimon-b-elazar») shammaiSchool d n) ↔
      d = fishEgg ∧ n = 0) := by
  cases d <;> simp [enough,number] <;> omega

/- SOURCE: :3. Cahana excludes a ruse. Compare only need-sized
and oven-filling batches, without assuming what is allowed
between them. Units are equal loaves. -/
def batch (via : Person) (view : Option Person) (ruse : Prop) (need capacity made : Nat) :=
  via = «rebbi-cahana-b-rebbi-hiyya-b-abba» ∧ ¬ ruse ∧
  0 < need ∧ need ≤ made ∧ made ≤ capacity ∧
  (made = need ∨ (view = some «rabbi-shimon-b-elazar» ∧ made = capacity))

theorem extra_bread (ruse : Prop) (need capacity made : Nat) :
    (batch «rebbi-cahana-b-rebbi-hiyya-b-abba» (some «rabbi-shimon-b-elazar»)
        ruse need capacity made ∧
     ¬ batch «rebbi-cahana-b-rebbi-hiyya-b-abba» none ruse need capacity made) ↔
    ¬ ruse ∧ 0 < need ∧ need < capacity ∧ made = capacity := by
  simp [batch]
  grind

theorem exact_surplus (need extra : Nat) (h : 0 < need) (k : 0 < extra) :
    ∀ capacity, batch «rebbi-cahana-b-rebbi-hiyya-b-abba» (some «rabbi-shimon-b-elazar»)
        False need capacity (need + extra) ↔ capacity = need + extra := by
  intro c
  simp [batch,h]
  omega

/- SOURCE: :5. The household incident does not by itself
dispense with any of the three proposed conditions. -/
def household (p via : Person) (kinds size unit : Nat) (declared : Prop) :=
  p = «rabbi-chiyya» ∧ via = «rav-chisda» ∧ 2 ≤ kinds ∧ unit ≤ size ∧ declared

theorem no_counterexample (k s u : Nat) (d : Prop)
    (h : household «rabbi-chiyya» «rav-chisda» k s u d) (two bulk stipulation : Prop) :
    (two → 2 ≤ k) ∧ (bulk → u ≤ s) ∧ (stipulation → d) := by
  exact ⟨fun _ => h.2.2.1,fun _ => h.2.2.2.1,fun _ => h.2.2.2.2⟩

end Talmud.FestivalPreparation
