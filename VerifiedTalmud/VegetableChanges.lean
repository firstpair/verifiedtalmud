import VerifiedTalmud.Catalog

namespace Talmud.VegetableChanges
open Catalog

/- SOURCE: Jerusalem Pesachim 2:5:1,4. Reports from Johanan concerning
a pickled olive and a boiled vegetable, Samuel's supporting inference,
Zeira's lupines and the independent issue of bitterness.
MODELING: Compare a specific produce blessing with the general one.
The two reported items are distinguished from lupines throughout.
A proposed bridge from a blessing to suitability is tested conditionally.
No ruling on the status of lupines as one of the enumerated herbs. -/

inductive Food where | olive | vegetable | lupine deriving DecidableEq
open Food

def oliveReport (via source : Person) (specific : Food → Prop) :=
  via = «rabbi-chiyya-b-abba» ∧ source = «rabbi-yochanan-b-napacha» ∧ specific olive

def cookedReport (via source : Person) (specific : Food → Prop) :=
  via = «rebbi-benjamin-bar-jephet» ∧ source = «rabbi-yochanan-b-napacha» ∧ ¬ specific vegetable

def observed (speaker : Person) (specific : Food → Prop) :=
  speaker = «rav-zera» ∧ specific lupine

theorem compatible (l : Prop) :
    ∃ s, oliveReport «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» s ∧
      cookedReport «rebbi-benjamin-bar-jephet» «rabbi-yochanan-b-napacha» s ∧
      (s lupine ↔ l) := by
  exact ⟨(fun | .olive => True | .vegetable => False | .lupine => l),
    ⟨rfl,rfl,trivial⟩,⟨rfl,rfl,id⟩,Iff.rfl⟩

theorem classified (s : Food → Prop)
    (a : oliveReport «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» s)
    (b : cookedReport «rebbi-benjamin-bar-jephet» «rabbi-yochanan-b-napacha» s)
    (z : observed «rav-zera» s) (x : Food) :
    s x ↔ x ≠ vegetable := by
  cases x <;> simp [a.2.2,b.2.2,z.2]

def boiled (x : Food) := x ≠ olive

theorem noBoilingCriterion (s : Food → Prop)
    (b : cookedReport «rebbi-benjamin-bar-jephet» «rabbi-yochanan-b-napacha» s)
    (z : observed «rav-zera» s) :
    ¬ ∃ rule : Prop → Prop, ∀ x, rule (boiled x) ↔ s x := by
  rintro ⟨f,k⟩
  have eq : boiled vegetable = boiled lupine := by simp [boiled]
  have h := (k lupine).mpr z.2
  rw [← eq] at h
  exact b.2.2 ((k vegetable).mp h)

def inference (p : Person) (unchanged fit : Prop) :=
  p = «rabbi-shmuel-b-yitzhak» ∧ (unchanged → fit)

theorem neededBridge (unchanged fit : Prop) (h : ¬ fit) :
    inference «rabbi-shmuel-b-yitzhak» unchanged fit ↔ ¬ unchanged := by
  simp [inference,h]

theorem bitternessMatters (bitter : Prop) :
    (∀ unchanged fit, (unchanged ∧ bitter → fit) → ¬ fit → ¬ unchanged) ↔ bitter := by
  constructor
  · intro h
    exact Classical.byContradiction (fun no =>
      h True False (fun k => no k.2) id trivial)
  · exact fun h _ _ law no yes => no (law ⟨yes,h⟩)

end Talmud.VegetableChanges
