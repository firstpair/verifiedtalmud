import VerifiedTalmud.Catalog

namespace Talmud.Waterways
open Catalog

/- SOURCE: Moed Katan 4a:10–15. The anonymous Aramaic at 4a:13
leaves the names implicit. Follow the English allocation only for
the comparison and limit the domain to the collected waters at issue. -/
def allowed (speaker : Person) (steady : Bool) := speaker = «rav-ashi» ∧ steady = true

def chain (reporter intermediary teacher : Person) (steady : Bool) :=
  reporter = «rav-zera» ∧ intermediary = «rabba-bar-yirmeya» ∧
  teacher = «shmuel-(amora)» ∧ steady = true

theorem rain_dispute (steady : Bool) :
    (allowed «rav-ashi» steady ∧ ¬ allowed «rabbi-yochanan-b-napacha» steady) ↔
    steady = true := by
  cases steady <;> unfold allowed <;> decide

theorem babylonian_pools (steady : Bool)
    (h : chain «rav-zera» «rabba-bar-yirmeya» «shmuel-(amora)» steady) :
    allowed «rav-ashi» steady ∧ ¬ allowed «rabbi-yochanan-b-napacha» steady :=
  (rain_dispute _).mpr h.2.2.2

/- SOURCE: 4a:16–17. For a channel passing between the pools,
assume steady positive daily capacity. Rav Pappa demands a strict
majority at one time. The day is our unit for comparing capacities.
Rav Ashi does not stipulate an exact maximum number of days. -/
def channel (speaker : Person) (area capacity : Nat) :=
  0 < area ∧ 0 < capacity ∧ (speaker = «rav-ashi» ∨
    (speaker = «rav-pappa» ∧ area < 2 * capacity))

theorem exact_capacity (area capacity : Nat) :
    (channel «rav-ashi» area capacity ∧ ¬ channel «rav-pappa» area capacity) ↔
    0 < capacity ∧ 2 * capacity ≤ area := by
  simp [channel,show «rav-pappa» ≠ «rav-ashi» by decide]
  omega

theorem just_half (capacity : Nat) (h : 0 < capacity) :
    (channel «rav-ashi» (2 * capacity) capacity ∧
      ¬ channel «rav-pappa» (2 * capacity) capacity) ∧
    channel «rav-pappa» (2 * capacity - 1) capacity := by
  rw [exact_capacity]
  simp [channel]
  omega

theorem three_days (area capacity : Nat)
    (h : 2 * capacity < area) (k : area ≤ 3 * capacity) :
    channel «rav-ashi» area capacity ∧ ¬ channel «rav-pappa» area capacity := by
  rw [exact_capacity]
  omega

/- 4a:18–19. Take Abaye's condition cumulatively. -/
def trickle (speaker : Person) (drips spring : Bool) :=
  drips = true ∧ (speaker = «rabbi-yirmeyah» ∨ (speaker = abaye ∧ spring = true))

theorem residual_flow (drips spring : Bool) :
    (trickle «rabbi-yirmeyah» drips spring ∧ ¬ trickle abaye drips spring) ↔
    drips = true ∧ spring = false := by
  cases drips <;> cases spring <;> unfold trickle <;> decide

/- 4b:5–9. Neither reason is assigned to its individual speaker.
The first proposal uses immediate water, but the objection adds
the independent concern about planting. The revised test turns
on moving the soil far away. The two readings then differ over
whether this still looks like hoeing. -/
def initial (flow far : Bool) (appearance banks : Prop) :=
  (appearance ↔ flow = false) ∧ (banks ↔ far = false)

def revision (first second : Person) (flow far : Bool) (strict lenient : Prop) :=
  first = «rav-zera» ∧ second = «rebbi-abba-b-rebbi-mamal» ∧
  (strict ↔ flow = false ∨ far = false) ∧
  (lenient ↔ far = false ∨ (flow = false ∧ far = false))

theorem first_proposal (a b x y : Prop) (h : initial true false a b)
    (k : revision «rav-zera» «rebbi-abba-b-rebbi-mamal» true false x y) :
    (¬ a ∧ b) ∧ (x ∧ y) := by
  simp [initial,revision] at h k
  exact ⟨h,k⟩

theorem decisive_case (flow far : Bool) (x y : Prop)
    (k : revision «rav-zera» «rebbi-abba-b-rebbi-mamal» flow far x y) :
    (x ∧ ¬ y) ↔ flow = false ∧ far = true := by
  rw [k.2.2.1,k.2.2.2]
  cases flow <;> cases far <;> simp

/- 4b:14–16. Use half-handbreadths. The fourth row is an open
question. No extrapolation to new dredging profiles. -/
inductive Repair where | shallow | standard | deep | openCase
  deriving DecidableEq
open Repair

def before : Repair → Nat | shallow => 1 | standard => 2 | deep | openCase => 4
def after : Repair → Nat | shallow => 6 | standard => 12 | deep => 24 | openCase => 14
def repair (authority : Person) (u : Bool) (r : Repair) :=
  authority = «rabbi-abba» ∧ (r = standard ∨ (r = openCase ∧ u = true))

theorem ratio_fails (u : Bool) :
    (∀ r, r ≠ openCase → after r = 6 * before r) ∧
    repair «rabbi-abba» u standard ∧ ¬ repair «rabbi-abba» u shallow ∧
      ¬ repair «rabbi-abba» u deep := by
  constructor
  · intro r
    cases r <;> simp [after,before]
  · simp [repair]

theorem equal_work (u : Bool) :
    (∀ i j, after i - before i = after j - before j →
      (repair «rabbi-abba» u i ↔ repair «rabbi-abba» u j)) ↔ u = true := by
  constructor
  · intro h
    simpa [repair] using h standard openCase (by decide)
  · rintro rfl i j
    cases i <;> cases j <;> simp [repair,after,before]

end Talmud.Waterways
