import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 27a:3–12.
MODEL: Count occupied meal slots, each at most once. Distinguish
Rabbi Eliezer's initial quota, the Sages' first-night requirement, and the
position after retraction as reported by Beira in Rabbi Ami's name.
-/

namespace Talmud.FestivalMeals
open Catalog

/-- Daytime, first night and subsequent nights are separate coordinates. -/
structure Record where
  day : Nat
  first : Nat
  later : Nat

def possible (r : Record) : Prop := r.day ≤ 7 ∧ r.first ≤ 1 ∧ r.later ≤ 6

def quota (sage : Person) (r : Record) : Prop :=
  sage = «rabbi-eliezer-b-hyrcanus» ∧ r.day = 7 ∧ r.first + r.later = 7

def analogy (speaker teacher : Person) (r : Record) : Prop :=
  speaker = «rabbi-yochanan-b-napacha» ∧ teacher = «rabbi-shimon-b-yehotsadak» ∧ r.first = 1

def revised (reporter interpreter sage : Person) (r : Record) (extra : Bool) : Prop :=
  reporter = «beira» ∧ interpreter = «rabbi-ammi» ∧ sage = «rabbi-eliezer-b-hyrcanus» ∧
    (r.first = 1 ∨ extra = true)

theorem totalTest (r : Record) (h : possible r) :
    quota «rabbi-eliezer-b-hyrcanus» r ↔ r.day + r.first + r.later = 14 := by
  simp only [quota, true_and]
  unfold possible at h
  omega

theorem impliesFirst (r : Record) (h : possible r)
    (q : quota «rabbi-eliezer-b-hyrcanus» r) :
    analogy «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» r := by
  unfold quota at q
  unfold possible at h
  exact ⟨rfl,rfl,by omega⟩

theorem oneADay (r : Record) (h : r.day + r.first + r.later ≤ 7) :
    ¬ quota «rabbi-eliezer-b-hyrcanus» r ∧
    7 ≤ 14 - (r.day + r.first + r.later) := by
  unfold quota
  omega

theorem equalCounts (n : Nat) (h : 1 ≤ n ∧ n ≤ 13) :
    ∃ r s, possible r ∧ possible s ∧ r.day + r.first + r.later = n ∧
      s.day + s.first + s.later = n ∧
      analogy «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» r ∧
      ¬ analogy «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» s := by
  refine ⟨⟨min 7 (n-1), 1, n-8⟩,⟨min 7 n, 0, n-7⟩,?_⟩
  simp [possible, analogy]
  omega

theorem compensation (r : Record) (extra : Bool) (h : possible r) :
    (revised «beira» «rabbi-ammi» «rabbi-eliezer-b-hyrcanus» r extra ∧
    ¬ analogy «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» r) ↔
    r.first = 0 ∧ extra = true := by
  unfold possible at h
  cases extra <;> simp [revised, analogy] <;> omega

theorem ordinaryBread (r : Record) :
    revised «beira» «rabbi-ammi» «rabbi-eliezer-b-hyrcanus» r false ↔
    analogy «rabbi-yochanan-b-napacha» «rabbi-shimon-b-yehotsadak» r := by
  simp [revised, analogy]

theorem cannotRestore (r : Record) (h : possible r) (miss : r.first = 0) :
    revised «beira» «rabbi-ammi» «rabbi-eliezer-b-hyrcanus» r true ∧
    ¬ quota «rabbi-eliezer-b-hyrcanus» r ∧ r.day + r.later ≤ 13 := by
  unfold possible at h
  simp [revised, quota, miss]
  omega

end Talmud.FestivalMeals
