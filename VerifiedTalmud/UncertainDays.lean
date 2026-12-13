import VerifiedTalmud.Catalog

namespace Talmud.UncertainDays
open Catalog

/- SOURCE: Jerusalem Niddah 3:5:1. The dispute is about the
ritual categories to take into account in the specified case
of uncertainty. Model the two birth schedules only, keeping
the further niddah possibility separate.

MODELING: day numbers start at one. Interpret the named days
as inclusive thresholds. These are textual classifications,
without any biological, medical or practical inference. -/
inductive Schedule where | first | second
  deriving DecidableEq
open Schedule

def considered (p : Option Person) (day : Nat) (s : Schedule) :=
  (p = none ∨ p = some «rabbi-yishmael-b-elisha») ∧
  if p = some «rabbi-yishmael-b-elisha» ∧ s = second then 81 ≤ day else 41 ≤ day

theorem disputed_interval (day : Nat) (s : Schedule) :
    (considered none day s ∧ ¬ considered (some «rabbi-yishmael-b-elisha») day s) ↔
    s = second ∧ 41 ≤ day ∧ day ≤ 80 := by
  cases s <;> simp [considered] <;> omega

theorem same_questions (day : Nat) :
    (∀ s, considered (some «rabbi-yishmael-b-elisha») day s ↔ considered none day s) ↔
    day ≤ 40 ∨ 81 ≤ day := by
  constructor
  · intro h
    have := h second
    simp [considered] at this
    omega
  · intro h s
    cases s <;> simp [considered] <;> omega

theorem interval_uncertainty (lo hi : Nat) (ordered : lo ≤ hi) :
    (∃ day, lo ≤ day ∧ day ≤ hi ∧ considered none day second ∧
      ¬ considered (some «rabbi-yishmael-b-elisha») day second) ↔ lo ≤ 80 ∧ 41 ≤ hi := by
  constructor
  · rintro ⟨d,a,b,h⟩
    have := (disputed_interval _ _).mp h
    omega
  · intro h
    exact ⟨max lo 41,by omega,by omega,(disputed_interval _ _).mpr ⟨rfl,by omega,by omega⟩⟩

theorem forced_difference (lo hi : Nat) (ordered : lo ≤ hi) :
    (∀ day, lo ≤ day → day ≤ hi →
      considered none day second ∧ ¬ considered (some «rabbi-yishmael-b-elisha») day second) ↔
    41 ≤ lo ∧ hi ≤ 80 := by
  constructor
  · intro h
    have a := (disputed_interval _ _).mp (h lo (Nat.le_refl _) ordered)
    have b := (disputed_interval _ _).mp (h hi ordered (Nat.le_refl _))
    exact ⟨a.2.1,b.2.2⟩
  · intro h d a b
    exact (disputed_interval _ _).mpr ⟨rfl,by omega,by omega⟩

/- :3 reports two approaches to the majority test in the
atypical case. Rabbi Yonatan sides with Rabbi Yohanan and
Resh Lakish with Rabbi Elazar. "decisive" records the special
head criterion and "majority" the ordinary criterion. Their
relationship is left as a parameter. -/
def threshold (p : Person) (decisive majority : Prop) :=
  ((p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-yonatan») ∧ (decisive ∨ majority)) ∨
  ((p = «rabbi-elazar-b-pedat» ∨ p = «rabbi-shimon-b-lakish») ∧ majority)

theorem same_tests (d m : Prop) :
    (threshold «rabbi-yochanan-b-napacha» d m ↔ threshold «rabbi-yonatan» d m) ∧
    (threshold «rabbi-elazar-b-pedat» d m ↔ threshold «rabbi-shimon-b-lakish» d m) ∧
    ((threshold «rabbi-yonatan» d m ∧ ¬ threshold «rabbi-shimon-b-lakish» d m) ↔ d ∧ ¬m) := by
  simp [threshold,«rabbi-yochanan-b-napacha»,«rabbi-yonatan»,
    «rabbi-elazar-b-pedat»,«rabbi-shimon-b-lakish»]
  grind

theorem collapse (A : Type) (d m : A → Prop) :
    (∀ a, threshold «rabbi-yonatan» (d a) (m a) ↔
      threshold «rabbi-shimon-b-lakish» (d a) (m a)) ↔
    ∀ a, d a → m a := by
  simp [threshold,«rabbi-yochanan-b-napacha»,«rabbi-yonatan»,
    «rabbi-elazar-b-pedat»,«rabbi-shimon-b-lakish»]

end Talmud.UncertainDays
