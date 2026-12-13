import VerifiedTalmud.Catalog
/-! Jerusalem Moed Katan 3:5:1–3:6:2. After the destruction.
Separate each partial statement from possible full assignments.
The only meaning modeled here is interruption of mourning. -/
namespace Talmud.FestivalRoster
open Catalog
inductive Day | weeks | newYear | atonement deriving DecidableEq
open Day
def agrees (p : Person) (f : Day → Prop) :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ ¬ f weeks) ∨
  (p = «rabban-gamliel» ∧ f newYear ∧ f atonement)
def sages (d : Day) := d = weeks

theorem independent (f : Day → Prop) :
    (agrees «rabbi-eliezer-b-hyrcanus» f ∧ agrees «rabban-gamliel» f) ↔
      ∀ d, f d ↔ ¬ sages d := by
  simp [agrees,«rabbi-eliezer-b-hyrcanus»,«rabban-gamliel»,sages]
  constructor
  · rintro ⟨h,g,k⟩ d; cases d <;> simp [h,g,k]
  · intro h; exact ⟨fun c => (h _).mp c rfl,(h _).mpr (by decide),(h _).mpr (by decide)⟩

theorem possible : ∃ f, agrees «rabbi-eliezer-b-hyrcanus» f ∧ agrees «rabban-gamliel» f :=
  ⟨fun d => ¬ sages d,(independent _).mpr (fun _ => Iff.rfl)⟩

theorem unassigned (x y : Prop) :
    ∃ f, agrees «rabbi-eliezer-b-hyrcanus» f ∧ (f newYear ↔ x) ∧ (f atonement ↔ y) :=
  ⟨fun d => match d with | weeks => False | newYear => x | atonement => y,
    Or.inl ⟨rfl,id⟩,Iff.rfl,Iff.rfl⟩

def liftRule (f : Day → Prop) (d : Day) (before threshold : Nat) :=
  f d ∧ threshold ≤ before

theorem disagreement (f : Day → Prop) (d : Day) (n t : Nat)
    (e : agrees «rabbi-eliezer-b-hyrcanus» f) (g : agrees «rabban-gamliel» f) :
    ¬ (liftRule f d n t ↔ liftRule sages d n t) ↔ t ≤ n := by
  have h := (independent f).mp ⟨e,g⟩ d
  unfold liftRule; grind

theorem short_only (f : Day → Prop) (d : Day) (n : Nat)
    (e : agrees «rabbi-eliezer-b-hyrcanus» f) (g : agrees «rabban-gamliel» f) :
    (¬ (liftRule f d n 3 ↔ liftRule sages d n 3) ∧
        (liftRule f d n 8 ↔ liftRule sages d n 8)) ↔ 3 ≤ n ∧ n < 8 := by
  have := disagreement f d n 8 e g
  rw [disagreement f d n 3 e g]; grind

def weeksCredit (house : Person) (prior value : Nat) :=
  house = «rabbi-yannai» ∧ (value = prior+7 ∨ value = 7+7)

theorem fork (v : Nat) :
    weeksCredit «rabbi-yannai» 3 v ↔ v = 10 ∨ v = 14 := by simp [weeksCredit]

theorem left (v : Nat) (h : weeksCredit «rabbi-yannai» 3 v) :
    30-v = 20 ∨ 30-v = 16 := by
  rw [fork] at h; omega
end Talmud.FestivalRoster
