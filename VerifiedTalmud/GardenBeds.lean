import VerifiedTalmud.Catalog

namespace Talmud.GardenBeds
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Kilayim 3:1–3. Arithmetic consistency
of the proposed layouts is separate from geometric feasibility. -/
def thirteen (a b : Person) (sides middle : Nat) : Prop :=
  a = «rabbi-yitzhak» ∧ b = «rabbi-ammi» ∧ 3*sides + middle = 13

theorem count_requires_four (n : Nat) :
    thirteen «rabbi-yitzhak» «rabbi-ammi» n 1 ↔ n = 4 := by
  simp [thirteen]
  omega

def eighteen (reporter source : Person) (sides middle : Nat) : Prop :=
  reporter = «rabbi-chiyya» ∧ source = «rabbi-yehudah-b-ilai» ∧ 3*sides + middle = 18

theorem changed_middle (n m : Nat)
    (old : thirteen «rabbi-yitzhak» «rabbi-ammi» n 1) :
    eighteen «rabbi-chiyya» «rabbi-yehudah-b-ilai» n m ↔ m = 6 := by
  rw [count_requires_four] at old
  simp [eighteen,old]
  omega

/-- 3:1:6. The twenty-five is a challenge to the interpretation
of the handbreadth rule, not an accepted permission. -/
def proposed (p : Person) (sides perSide : Nat) : Nat :=
  if p = «rav-zera» then sides * perSide + 1 else 0

theorem doubled_border (n : Nat) :
    proposed «rav-zera» n 6 + 1 = 2 * proposed «rav-zera» n 3 ∧
    (proposed «rav-zera» n 6 = 25 ↔ proposed «rav-zera» n 3 = 13) := by
  simp [proposed]
  omega

/-! 3:2:1,3. A valid border shrank. Compare only the original
and later batches. The latter were planted contrary to instruction. -/
inductive Batch where
  | first | next
  deriving DecidableEq

def mayStart (p : Person) (b : Batch) : Prop :=
  p = «rabbi-ammi» ∧ b = .first

def mayRemain (p : Person) (b : Batch) (firstRemains : Prop) : Prop :=
  p = «rabbi-ammi» ∧ (b = .first ∨ firstRemains)

theorem permission_gap (b : Batch) (old : Prop) :
    (mayRemain «rabbi-ammi» b old ∧ ¬ mayStart «rabbi-ammi» b) ↔ b = .next ∧ old := by
  cases b <;> simp [mayRemain,mayStart]

def response (asker : Person) (removed : Batch) : Prop :=
  asker = «rabbi-yirmeyah» ∧
    match removed with
    | .first => mayRemain «rabbi-ammi» .next False
    | .next => mayRemain «rabbi-ammi» .first True

theorem history_matters :
    ¬ ∃ f : Nat → Prop, ∀ removed : Batch,
      response «rabbi-yirmeyah» removed ↔ f 1 := by
  rintro ⟨f,h⟩
  have a := h .first
  have b := h .next
  simp [response,mayRemain] at a b
  exact a b

/-! 3:2:4. Two sayings, one per reporter. Explicitly reconstruct
the attribution from the further evidence, not from listing order. -/
inductive Saying where
  | adjoining | reduced
  deriving DecidableEq

def transmission (source : Person) (r : Person → Saying) : Prop :=
  source = «rabbi-yochanan-b-napacha» ∧ r «rav-zera» ≠ r «rabbi-ammi»

theorem unresolved_assignment (s : Saying) :
    ∃ r, transmission «rabbi-yochanan-b-napacha» r ∧ r «rav-zera» = s := by
  let other := match s with | .adjoining => Saying.reduced | .reduced => .adjoining
  refine ⟨fun p => if p = «rav-zera» then s else other, ?_⟩
  cases s <;> simp [other,transmission,«rav-zera»,«rabbi-ammi»]

theorem attribution_recovered (r : Person → Saying)
    (h : transmission «rabbi-yochanan-b-napacha» r) :
    r «rav-zera» = .adjoining ↔ r «rabbi-ammi» = .reduced := by
  have diff := h.2
  cases h₁ : r «rav-zera» <;> cases h₂ : r «rabbi-ammi» <;> simp_all

/-- The proposal before Rabbi Samuel bar Abin trades one stalk for
multiple rows. Compare counts only, with no estimate of crop value. -/
def gain (p : Person) (rows stalksPerRow : Nat) : Prop :=
  p = «rebbi-samuel-b-abin» ∧ 1 < rows * stalksPerRow

theorem exchange_gain (r n : Nat) (many : 2 ≤ r) :
    gain «rebbi-samuel-b-abin» r n ↔ 0 < n := by
  simp [gain]
  constructor
  · intro h
    by_cases zero : n = 0
    · simp [zero] at h
    · omega
  · intro h
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2*1) (Nat.mul_le_mul many h)

/-! 3:3:1–4. Restrict the row dispute to one and two. Separately
compare the required furrow lengths, assuming full width. -/
def rows (p : Person) (n : Nat) : Prop :=
  n = 1 ∨ (n = 2 ∧ (p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish»))

theorem paired_reading (n : Nat) :
    ((rows «rabbi-yochanan-b-napacha» n ∧ rows «rabbi-shimon-b-lakish» n) ∧
      ¬ rows «shmuel-(amora)» n) ↔ n = 2 := by
  simp [rows,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  omega

def furrow (p : Person) (field length : Nat) : Prop :=
  length ≤ field ∧
   ((p = «rabbi-yishmael-b-elisha» ∧ field = length) ∨
    (p = «rabbi-akiva» ∧ 6 ≤ length))

theorem shorter_furrow (n : Nat) :
    (∃ d, furrow «rabbi-akiva» n d ∧ ¬ furrow «rabbi-yishmael-b-elisha» n d) ↔
    6 < n := by
  simp [furrow,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨6,by omega⟩

theorem six_only (n : Nat) (size : 6 ≤ n) :
    (∀ d, furrow «rabbi-akiva» n d ↔ furrow «rabbi-yishmael-b-elisha» n d) ↔
      n = 6 := by
  simp [furrow,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]
  constructor
  · intro h
    have a := size
    have b := h 6
    omega
  · intro h d
    omega

end Talmud.GardenBeds
