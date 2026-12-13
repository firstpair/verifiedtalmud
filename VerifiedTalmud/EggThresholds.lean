import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 98a:8–12,17–18, 98b:4–5. Separate counted eggs
from volumes. One problematic egg is assumed. Its type and whether
it imparts flavor are outside the model (see 98a:1–6).
DISPUTE: Rabbi Zeira takes Rav Shemen's formulation to imply an
inclusive total. The parallel report did not resolve what was counted.
Rabbi Helbo's version from Rav Huna expressly adds the egg.
MODELING: Extend the stated adjacent counts monotonically. Use
integer volume units in the separate ratio models, with no claim
about actual proportions or applicable halakhah. Names designate
transmission or interpretation, not independent decisions by every
person in a chain. No choice between catalog candidates for Rav Asi.
-/

namespace Talmud.EggThresholds
open Catalog

def reading (a b teacher : Person) (inclusive : Bool) (good : Nat) :=
  a = «rabbi-yaakov-b-idi» ∧ b = «rabbi-shmuel-b-nahmani» ∧
  teacher = «rabbi-yehoshua-b-levi» ∧ 61 ≤ good + (if inclusive then 1 else 0)

def inferred (listener reporter link : Person) (good : Nat) :=
  listener = «rav-zera» ∧ reporter = «rav-shemen-bar-abba» ∧
  link = «rabbi-biryam» ∧ good+1 ≥ 61

def explicitCount (reporter teacher : Person) (good : Nat) :=
  reporter = «rabbi-helbo» ∧ teacher = «rav-huna» ∧ good ≥ 61

theorem plausible (g : Nat) :
    (∃ b, reading «rabbi-yaakov-b-idi» «rabbi-shmuel-b-nahmani»
       «rabbi-yehoshua-b-levi» b g) ↔
    inferred «rav-zera» «rav-shemen-bar-abba» «rabbi-biryam» g := by
  simp [reading, inferred, Bool.exists_bool]
  omega

theorem robust (g : Nat) :
    (∀ b, reading «rabbi-yaakov-b-idi» «rabbi-shmuel-b-nahmani»
       «rabbi-yehoshua-b-levi» b g) ↔
    explicitCount «rabbi-helbo» «rav-huna» g := by
  simp [reading, explicitCount, Bool.forall_bool]
  omega

theorem only_distinguishing_count (g : Nat) :
    (¬ (inferred «rav-zera» «rav-shemen-bar-abba» «rabbi-biryam» g ↔
        explicitCount «rabbi-helbo» «rav-huna» g)) ↔ g+1 = 61 := by
  simp [inferred, explicitCount]
  omega

theorem experiments (samples : Nat → Prop) :
    (∀ g, samples g → (inferred «rav-zera» «rav-shemen-bar-abba» «rabbi-biryam» g ↔
      explicitCount «rabbi-helbo» «rav-huna» g)) ↔ ¬ samples 60 := by
  constructor
  · intro h s
    have d := (only_distinguishing_count 60).mpr rfl
    exact d (h 60 s)
  · intro h g s
    apply Classical.byContradiction
    intro diff
    have := (only_distinguishing_count g).mp diff
    have heq : g = 60 := by omega
    exact h (heq ▸ s)

theorem minimum_extra (g n : Nat) :
    (explicitCount «rabbi-helbo» «rav-huna» (g+n) ∧
      ∀ k, k < n → ¬ explicitCount «rabbi-helbo» «rav-huna» (g+k)) ↔
    n = 61-g := by
  simp only [explicitCount, eq_self, true_and]
  constructor
  · rintro ⟨h,k⟩
    by_cases a : 61-g < n
    · have := k _ a
      omega
    · omega
  · intro h
    refine ⟨by omega, ?_⟩
    intros
    omega

/-- For a fixed half-olive-bulk, count the permitted portion in
half-olive-bulks as well. The first test is a rejected proposal. -/
def halfMeasure (speaker : Person) (permitted : Nat) :=
  (speaker = «mar-b-rav-ashi» ∧ permitted ≥ 30) ∨
  (speaker = «rav-ashi» ∧ permitted ≥ 60)

theorem half_units (n : Nat) :
    (halfMeasure «mar-b-rav-ashi» n ∧ ¬ halfMeasure «rav-ashi» n) ↔
      30 ≤ n ∧ n < 60 := by
  simp [halfMeasure, «mar-b-rav-ashi», «rav-ashi»]

theorem whole_units (n : Nat) :
    halfMeasure «rav-ashi» (2*n) ↔ n ≥ 30 := by
  simp [halfMeasure, «mar-b-rav-ashi», «rav-ashi»]
  omega

/-- The two versions transmitted in Bar Kappara's name. -/
def sufficient (speaker sourceTeacher : Person) (f g : Nat) :=
  sourceTeacher = «bar-kappara» ∧
  ((speaker = «rabbi-chiyya-b-abba» ∧ 60*f ≤ g) ∨
   (speaker = «rabbi-shmuel-b-yitzhak» ∧ 100*f ≤ g))

theorem ratio_disagreement (f g : Nat) :
    (sufficient «rabbi-chiyya-b-abba» «bar-kappara» f g ∧
      ¬ sufficient «rabbi-shmuel-b-yitzhak» «bar-kappara» f g) ↔
    60*f ≤ g ∧ g < 100*f := by
  simp [sufficient, «rabbi-chiyya-b-abba», «rabbi-shmuel-b-yitzhak»]

def exactRatio (reporter : Person) (f g : Nat) :=
  (reporter = «rabbi-chiyya-b-abba» ∧ g = 60*f) ∨
  (reporter = «rabbi-shmuel-b-yitzhak» ∧ g = 100*f)

theorem compatible_bases (meat other bone otherBone : Nat)
    (m : exactRatio «rabbi-shmuel-b-yitzhak» meat other) :
    exactRatio «rabbi-chiyya-b-abba» (meat+bone) (other+otherBone) ↔
    60*bone = 40*meat + otherBone := by
  simp [exactRatio, «rabbi-chiyya-b-abba», «rabbi-shmuel-b-yitzhak»] at m ⊢
  omega

theorem possible_bones (meat other bone : Nat)
    (m : exactRatio «rabbi-shmuel-b-yitzhak» meat other) :
    (∃ b, exactRatio «rabbi-chiyya-b-abba» (meat+bone) (other+b)) ↔
    3*bone ≥ 2*meat := by
  simp only [compatible_bases meat other bone _ m]
  constructor
  · rintro ⟨b,h⟩
    omega
  · intro h
    exact ⟨60*bone-40*meat, by omega⟩

theorem equal_scaling_fails (meat other bone otherBone : Nat) (pos : 0 < meat)
    (m : exactRatio «rabbi-shmuel-b-yitzhak» meat other)
    (b : exactRatio «rabbi-shmuel-b-yitzhak» bone otherBone) :
    ¬ exactRatio «rabbi-chiyya-b-abba» (meat+bone) (other+otherBone) := by
  rw [compatible_bases meat other bone otherBone m]
  simp [exactRatio, «rabbi-chiyya-b-abba», «rabbi-shmuel-b-yitzhak»] at b
  omega

end Talmud.EggThresholds
