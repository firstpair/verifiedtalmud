import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah  2:3:2. Joshua ben Zeidal's wine was already cooked before being
left in custody. Contrast a prior prohibition, as in notes 164–165.
MODEL: operations on a pair of status flags. Contact denotes the
circumstance that would trigger the restriction for ordinary wine.
Only the libation-wine question is modeled.
-/
namespace Talmud.CookedWine
open Catalog

structure State where
  cooked : Bool
  barred : Bool
  deriving DecidableEq

def cook (s : State) : State := {s with cooked := true}

def handling (view : Person) (s t : State) :=
  view = «rabbi-shimon-b-lakish» ∧
    t = {s with barred := s.barred || !s.cooked}

theorem orderMatters (s t u : State)
    (before : handling «rabbi-shimon-b-lakish» s t)
    (after : handling «rabbi-shimon-b-lakish» (cook s) u) :
    cook t ≠ u ↔ s.cooked = false ∧ s.barred = false := by
  rw [before.2,after.2]
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

def custody (owner : Person) (s : State) :=
  owner = «rebbi-joshua-b-zeidal» ∧ s.cooked = true ∧ s.barred = false

inductive Chain (step : State → State → Prop) (start : State) : State → Prop
  | refl : Chain step start start
  | tail {mid last} : Chain step start mid → step mid last → Chain step start last

theorem repeated (s t : State) (c : custody «rebbi-joshua-b-zeidal» s)
    (chain : Chain (handling «rabbi-shimon-b-lakish») s t) : t = s := by
  induction chain with
  | refl => rfl
  | tail _ h ih =>
    rw [h.2,ih]
    simp [c.2.1]
    rw [← c.2.1]

theorem cookedAlone :
    ¬∃ test : Bool → Bool, ∀ s t, handling «rabbi-shimon-b-lakish» (cook s) t →
        test t.cooked = t.barred := by
  rintro ⟨f,h⟩
  have one := h ⟨false,false⟩ ⟨true,false⟩ ⟨rfl,rfl⟩
  have two := h ⟨false,true⟩ ⟨true,true⟩ ⟨rfl,rfl⟩
  exact Bool.false_ne_true (one.symm.trans two)

end Talmud.CookedWine
