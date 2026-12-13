import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 9b:14,18, 10a:16, 11a:10,13, 11b:4–6,13–15 and 12a:1.
MODEL: Distinguish designation from collective activation. The separate
question of release is tested under both proposed quantifiers. Model
the disqualification dispute without assigning its anonymous alternatives.
-/

namespace Talmud.RefugeClock
open Catalog

def completed (east west : Person) (e w now : Nat) : Prop :=
  east = «moses» ∧ west = «joshua» ∧ e ≤ now ∧ w ≤ now

def early (reader east : Person) (e w : Nat) : Prop :=
  reader = «rebbi-simai» ∧ east = «moses» ∧ e < w

theorem laterGoverns (e w now : Nat) :
    completed «moses» «joshua» e w now ↔ max e w ≤ now := by
  simp [completed]
  omega

theorem interval (e w now : Nat) (h : early «rebbi-simai» «moses» e w) :
    ¬ completed «moses» «joshua» e w e ∧
    ((e ≤ now ∧ ¬ completed «moses» «joshua» e w now) ↔ e ≤ now ∧ now < w) := by
  unfold early at h
  simp only [completed, true_and]
  omega

theorem earlierDesignation (e f w : Nat) (h : early «rebbi-simai» «moses» e w)
    (k : early «rebbi-simai» «moses» f w) :
    ∀ now, completed «moses» «joshua» e w now ↔ completed «moses» «joshua» f w now := by
  intro now
  unfold early at h k
  rw [laterGoverns, laterGoverns]
  omega

/-- No eligible officeholder gives no release under either reading. -/
def anyDeath (n dead : Nat) : Prop := 0 < dead ∧ dead ≤ n
def allDeaths (n dead : Nat) : Prop := 0 < n ∧ dead = n

theorem undecided (n d : Nat) :
    (anyDeath n d ∧ ¬ allDeaths n d) ↔ 0 < d ∧ d < n := by
  unfold anyDeath allDeaths
  omega

theorem distinguishable (n : Nat) :
    (∃ d, anyDeath n d ∧ ¬ allDeaths n d) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨d,h⟩
    rw [undecided] at h
    omega
  · intro h
    exact ⟨1,(undecided _ _).mpr (by omega)⟩

/-- Assume one holder of the additional category included by Rabbi Yehuda. -/
def extended (sage : Person) (n d more : Nat) (criterion : Nat → Nat → Prop) : Prop :=
  sage = «rabbi-yehudah-b-ilai» ∧ criterion (n+1) (d+more)

theorem anyExtension (n d extra : Nat) (hd : d ≤ n) (he : extra ≤ 1) :
    (extended «rabbi-yehudah-b-ilai» n d extra anyDeath ∧ ¬ anyDeath n d) ↔
    d = 0 ∧ extra = 1 := by
  simp only [extended, anyDeath, true_and]
  omega

theorem allExtension (n d extra : Nat) (he : extra ≤ 1) :
    (allDeaths n d ∧ ¬ extended «rabbi-yehudah-b-ilai» n d extra allDeaths) ↔
    n > 0 ∧ d = n ∧ extra = 0 := by
  simp only [extended, allDeaths, true_and]
  omega

/-- The two amoraim disagree. No directional attribution is supplied. -/
abbrev alternatives (a b : Person) (one two : Bool) : Prop :=
  ((a = «rabbi-ammi» ∧ b = «rabbi-yitzhak-nappaha») ∨
    (b = «rabbi-ammi» ∧ a = «rabbi-yitzhak-nappaha»)) ∧ one ≠ two

/-- 'continues' means prior tenure counts. Valid service may instead derive
    from a special exception for the service alone. -/
abbrev consistent (teacher : Person) (continues serviceOnly : Bool) : Prop :=
  ((teacher = «rabbi-yehoshua-b-hananyah») ↔
    (continues = true ∨ serviceOnly = true)) ∧
  (teacher = «rabbi-yehoshua-b-hananyah» ∨ teacher = «rabbi-eliezer-b-hyrcanus»)

theorem exceptionNeeded (x y : Bool)
    (h : alternatives «rabbi-ammi» «rabbi-yitzhak-nappaha» x y) :
    (∃ a b, consistent «rabbi-yehoshua-b-hananyah» x a ∧
            consistent «rabbi-yehoshua-b-hananyah» y b) ∧
    ¬ (consistent «rabbi-yehoshua-b-hananyah» x false ∧
       consistent «rabbi-yehoshua-b-hananyah» y false) := by
  revert h
  cases x <;> cases y <;> decide

theorem noSymmetry (x y : Bool)
    (h : alternatives «rabbi-ammi» «rabbi-yitzhak-nappaha» x y) :
    ¬ ∃ a b, consistent «rabbi-eliezer-b-hyrcanus» x a ∧
             consistent «rabbi-eliezer-b-hyrcanus» y b := by
  revert h
  cases x <;> cases y <;> decide

end Talmud.RefugeClock
