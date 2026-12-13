import VerifiedTalmud.Catalog

/-! Shabbat 35a:7–35b:1. Intervals are half open. Do not infer
a measurable duration for Rabbi Yose's blink. Allow either contact
or a gap between the two intervals. Shmuel's initial report is tested
within Rabbi Yose's view, not used to settle immersion under the
later ruling about eating teruma. -/
namespace Talmud.TwilightOrder
open Catalog

structure Span where
  start : Nat
  stop : Nat
  pos : start < stop

def overlaps (x y : Span) := ∃ t, x.start ≤ t ∧ t < x.stop ∧ y.start ≤ t ∧ t < y.stop
def before (p q : Person) (x y : Span) :=
  p = «rabbi-yehudah-b-ilai» ∧ q = «rabbi-yose-b-chalafta» ∧ x.stop ≤ y.start
def reading (p : Person) (x y : Span) :=
  p = «shmuel-(amora)» ∧ ∀ t, x.start ≤ t → t < x.stop → t < y.start

theorem exact_order (x y : Span) :
    reading «shmuel-(amora)» x y ↔ before «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» x y := by
  simp [reading,before]
  have := x.pos
  constructor
  · intro h
    have := h (x.stop-1) (by omega) (by omega)
    omega
  · intros; omega

theorem possible_overlap (x y : Span) :
    overlaps x y ↔ x.start < y.stop ∧ y.start < x.stop := by
  constructor
  · rintro ⟨_,h⟩; omega
  · intro h
    have := x.pos; have := y.pos
    exact ⟨max x.start y.start,by omega,by omega,by omega,by omega⟩

theorem consequence (x y : Span) (h : reading «shmuel-(amora)» x y) : ¬ overlaps x y := by
  rw [exact_order] at h
  rw [possible_overlap]; unfold before at h; omega

theorem reversal (x y : Span) :
    (¬ overlaps x y ∧ ¬ reading «shmuel-(amora)» x y) ↔ y.stop ≤ x.start := by
  have := x.pos; have := y.pos
  rw [possible_overlap,exact_order]; simp [before]; omega

theorem ends_too_early (x y : Span) (k : y.stop ≤ x.stop) :
    ¬ reading «shmuel-(amora)» x y := by
  have := y.pos
  rw [exact_order]; unfold before; omega

def applies (p : Person) (x y : Span) (t : Nat) (sabbath eating : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (sabbath ↔ x.start ≤ t) ∧ (eating ↔ y.stop ≤ t)

theorem waiting (x y : Span) (t : Nat) :
    applies «rabbi-yochanan-b-napacha» x y t True False ↔ x.start ≤ t ∧ t < y.stop := by
  simp [applies]

theorem nested (x y : Span) (t : Nat) (s e : Prop)
    (h : before «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» x y)
    (k : applies «rabbi-yochanan-b-napacha» x y t s e) : e → s := by
  have := x.pos; have := y.pos
  intro u
  have := k.2.2.mp u
  apply k.2.1.mpr
  unfold before at h; omega

theorem decomposition (x y : Span) (h : reading «shmuel-(amora)» x y) :
    y.stop-x.start = (x.stop-x.start) + (y.start-x.stop) + (y.stop-y.start) := by
  rw [exact_order] at h
  have := x.pos; have := y.pos; unfold before at h; omega

theorem free_gap (x : Span) (n : Nat) :
    ∃ y, reading «shmuel-(amora)» x y ∧ y.start-x.stop = n := by
  refine ⟨⟨x.stop+n,x.stop+n+1,by omega⟩,?_⟩
  rw [exact_order]; simp [before]
end Talmud.TwilightOrder
