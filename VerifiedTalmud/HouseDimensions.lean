import VerifiedTalmud.Catalog

namespace Talmud.HouseDimensions
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Bava Batra 6:2:1–3.
Separate the minimum dimensions discussed by contractors from
the different vertical reference points proposed for the Temple. -/

inductive Lodging where | wedding | smallHouse
  deriving DecidableEq

def speaker : Lodging → Person
  | .wedding => «rabbi-akiva»
  | .smallHouse => «rabbi-yishmael-b-elisha»

/-- Compare the prescribed footprints by containment, allowing
rotation. The second footprint is the small-house benchmark. -/
def fits (s : Lodging) (width length : Nat) : Prop :=
  let side := if s = .wedding then 4 else 6
  side ≤ min width length ∧ side + 2 ≤ max width length

theorem contrast (x y : Lodging) (a : speaker x = «rabbi-akiva»)
    (b : speaker y = «rabbi-yishmael-b-elisha») (w l : Nat) :
    (fits x w l ∧ ¬ fits y w l) ↔
    4 ≤ min w l ∧ 6 ≤ max w l ∧ (min w l < 6 ∨ max w l < 8) := by
  cases x <;> cases y <;> simp [speaker,«rabbi-akiva»,«rabbi-yishmael-b-elisha»,fits] at *
  omega

theorem perimeter_not_enough (x : Lodging) (a : speaker x = «rabbi-akiva»)
    (size : Nat) (big : 10 ≤ size) :
    ∃ w l w' l', w+l = size ∧ w'+l' = size ∧ fits x w l ∧ ¬ fits x w' l' := by
  cases x <;> simp [speaker,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at a
  exact ⟨4,size-4,3,size-3,by omega,by omega,by simp [fits]; omega,by simp [fits]; omega⟩

/-- The two heights in Rav Hamnuna the scribe's question, measured
to a shared upper limit. Localize the competing reference points. -/
inductive Marker where | inner | cherub
  deriving DecidableEq

def dialogue : Marker → Person × Person
  | .inner => («rav-hamnuna-the-scribe»,«rabbi-yirmeyah»)
  | .cherub => («rav-hamnuna-the-scribe»,«rabbi-abahu»)

def reconciles (m : Marker) (inner cherub : Nat) :=
  (if m = .inner then inner else cherub) + 20 = 30

theorem reference_forced (m : Marker)
    (h : dialogue m = («rav-hamnuna-the-scribe»,«rabbi-yirmeyah»)) (i c : Nat) :
    reconciles m i c ↔ i = 10 := by
  cases m <;> simp [dialogue,«rabbi-yirmeyah»,«rabbi-abahu»,reconciles] at *

theorem measurements_underdetermine (other : Nat) (inside : other ≤ 30) (diff : other ≠ 10) :
    ∃ i c, i ≤ 30 ∧ c ≤ 30 ∧ reconciles .inner i c ∧ ¬ reconciles .cherub i c ∧
      reconciles .cherub c i ∧ ¬ reconciles .inner c i := by
  exact ⟨10,other,by decide,inside,by simp [reconciles],by simp [reconciles,diff],
    by simp [reconciles],by simp [reconciles,diff]⟩

theorem floor_to_beams (m : Marker) (report : dialogue m =
    («rav-hamnuna-the-scribe»,«rabbi-abahu»)) (c : Nat) :
    (reconciles m 30 c ∧ ¬ reconciles .inner 30 c) ↔ c = 10 := by
  cases m <;> simp [dialogue,«rabbi-yirmeyah»,«rabbi-abahu»,reconciles] at *

/-- Rabbi Levi's report concerning the Ark. Compare two conventions
for whether the central object's own span is charged to the room. -/
inductive Convention where | include | omit
  deriving DecidableEq

def observer : Convention → Option Person
  | .include => none
  | .omit => some «rabbi-levi»

def span (v : Convention) (left object right : Nat) : Nat :=
  left + (if v = .include then object else 0) + right

theorem clearances (v : Convention) (a : observer v = some «rabbi-levi»)
    (l n r : Nat) (left : 10 ≤ l) (right : 10 ≤ r) :
    (span v l n r = 20 ∧ span .include l n r ≠ 20) ↔ l = 10 ∧ r = 10 ∧ 0 < n := by
  cases v <;> simp [observer,span] at *
  omega

end Talmud.HouseDimensions
