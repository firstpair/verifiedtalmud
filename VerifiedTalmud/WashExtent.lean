import VerifiedTalmud.Catalog

namespace Talmud.WashExtent
open Catalog
set_option autoImplicit false

/-! Chullin 106b:2–3. MODELING: represent the two indicated
joints by ordered cutoffs. No anatomical measurement is inferred. -/
inductive View where | split | strict | lenient
  deriving DecidableEq

def source : View → Person
  | .split => «rav»
  | .strict => «shmuel-(amora)»
  | .lenient => «rav-sheshet»

def enough (v : View) (teruma : Bool) (near far reach : Nat) :=
  (if v = .strict ∨ (v = .split ∧ teruma = true) then far else near) ≤ reach

theorem changes_by_food (v : View) (n f r : Nat) :
    (enough v false n f r ∧ ¬ enough v true n f r) ↔
    source v = «rav» ∧ n ≤ r ∧ r < f := by
  cases v <;> simp [source,«rav»,«shmuel-(amora)»,«rav-sheshet»,enough] <;> omega

theorem extremes (n f r : Nat) (order : n ≤ f) (t : Bool) :
    (∀ v, enough v t n f r) ↔ f ≤ r := by
  constructor
  · intro h
    simpa [enough] using h .strict
  · intro h v
    unfold enough
    split <;> omega

theorem uniquely_strict (v : View) (n f r : Nat) (between : n ≤ r) (short : r < f) :
    (¬ enough v false n f r) ↔ source v = «shmuel-(amora)» := by
  cases v <;> simp [source,«rav»,«shmuel-(amora)»,«rav-sheshet»,enough] <;> omega

theorem uniquely_lenient (v : View) (n f r : Nat) (between : n ≤ r) (short : r < f) :
    enough v true n f r ↔ source v = «rav-sheshet» := by
  cases v <;> simp [source,«rav»,«shmuel-(amora)»,«rav-sheshet»,enough] <;> omega

/-- The two speakers are witnesses to the stricter practice.
Classify the proposed necessity, not their personal motives. -/
def reported (p : Person) := p = «rabbi-ammi» ∨ p = «rabbi-miasha-b-b-r-yehoshua»

theorem priesthood_not_necessary (priest : Person → Prop)
    (levite : ¬ priest «rabbi-miasha-b-b-r-yehoshua») :
    ¬ ∀ p, reported p → priest p := by
  exact fun h => levite (h _ (Or.inr rfl))

theorem ammi_alone (priest : Person → Prop) (ammi : priest «rabbi-ammi»)
    (levite : ¬ priest «rabbi-miasha-b-b-r-yehoshua») :
    ∃ observations : Person → Prop, observations «rabbi-ammi» ∧
      (∀ p, observations p → priest p) ∧ ¬ (∀ p, reported p → priest p) := by
  exact ⟨fun p => p = «rabbi-ammi», rfl, fun _ h => h.symm ▸ ammi,
    priesthood_not_necessary priest levite⟩

end Talmud.WashExtent
