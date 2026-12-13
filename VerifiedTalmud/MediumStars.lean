import VerifiedTalmud.Twilight
/-! Shabbat 35b:2–3 and Jerusalem Berakhot 1:1. Compare the
three named counts only. Test the weakest coupling of the two
twilights that forces at least one act to fall on Shabbat.
This is a timing test, not a complete account of liability. -/
namespace Talmud.MediumStars
open Catalog Twilight
open Sighting Phase Resolution

def count : Sighting → Nat | one => 1 | two => 2 | three => 3
def classify (teacher : Person) (n : Nat) (p : Phase) :=
  teacher = «shmuel-(amora)» ∧
  ((n = 1 ∧ p = day) ∨ (n = 2 ∧ p = doubtful) ∨ (n = 3 ∧ p = night))

theorem parallel (s : Sighting) (p : Phase) :
    classify «shmuel-(amora)» (count s) p ↔
      authority .threeStars = «rabbi-abba-b-pappa» ∧ phase .threeStars s = p := by
  cases s <;> cases p <;> simp [classify,count,authority,phase]

theorem difference (s : Sighting) (r : Report)
    (h : authority r = «rabbi-yehudah-b-pazi») :
    ¬ classify «shmuel-(amora)» (count s) (phase r s) ↔ s = two := by
  rw [parallel]; simp only [show authority .threeStars = «rabbi-abba-b-pappa» from rfl,true_and]
  exact reports_differ .threeStars r s rfl h

structure Sky where
  large : Nat
  middle : Sighting
  small : Nat
def total (x : Sky) := x.large + count x.middle + x.small
def accepts (teacher : Person) (x : Sky) (p : Phase) :=
  teacher = «rabbi-yose-b-chalafta» ∧ classify «shmuel-(amora)» (count x.middle) p

theorem unchanged (x y : Sky) :
    (∀ p, accepts «rabbi-yose-b-chalafta» x p ↔ accepts «rabbi-yose-b-chalafta» y p) ↔
    x.middle = y.middle := by
  simp only [accepts,parallel,show authority .threeStars = «rabbi-abba-b-pappa» from rfl,true_and]
  constructor
  · intro h
    have e := (h (phase .threeStars x.middle)).mp rfl
    cases a : x.middle <;> cases b : y.middle <;> simp [a,b,phase] at *
  · intro h; rw [h]; simp

theorem cannot_use_total :
    ¬ ∃ f : Nat → Phase → Prop, ∀ x p, f (total x) p ↔ accepts «rabbi-yose-b-chalafta» x p := by
  rintro ⟨f,h⟩
  have t := (unchanged ⟨1,one,0⟩ ⟨0,two,0⟩).mp (fun p =>
    (h ⟨1,one,0⟩ p).symm.trans (h ⟨0,two,0⟩ p))
  contradiction

def supports (teacher : Person) (allows : Resolution → Resolution → Prop) :=
  teacher = «rabbi-yose-b-zevida» ∧ ∀ a b, allows a b → 1 ≤ gathered 1 0 1 a b

theorem weakest (allows : Resolution → Resolution → Prop) :
    supports «rabbi-yose-b-zevida» allows ↔ ¬ allows stillDay alreadyNight := by
  constructor
  · exact fun h u => (by decide : ¬ 1 ≤ 0) (h.2 _ _ u)
  · intro h
    refine ⟨rfl,fun a b k => ?_⟩
    cases a <;> cases b <;> first | exact (h k).elim | decide

theorem shared_reading :
    supports «rabbi-yose-b-zevida» (fun a b => a = b) :=
  (weakest _).mpr (by decide)

theorem more_than_one :
    ∃ allows, supports «rabbi-yose-b-zevida» allows ∧
      ∃ a b, allows a b ∧ gathered 1 0 1 a b = 2 := by
  refine ⟨fun a b => a = alreadyNight ∨ a = b,(weakest _).mpr (by decide),?_⟩
  exact ⟨alreadyNight,stillDay,.inl rfl,rfl⟩

theorem exactly_one (allows : Resolution → Resolution → Prop) :
    (∀ a b, allows a b → gathered 1 0 1 a b = 1) ↔ (∀ a b, allows a b → a = b) := by
  simp only [gathered,Nat.add_zero,exactly_one_iff_same]

theorem no_independence :
    ¬ supports «rabbi-yose-b-zevida» (fun _ _ => True) := by simp [weakest]
end Talmud.MediumStars
