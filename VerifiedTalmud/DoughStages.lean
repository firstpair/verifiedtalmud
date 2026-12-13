import VerifiedTalmud.Catalog

namespace Talmud.DoughStages
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Challah 1:3:9–13 and 3:1:1,5–8.
The grouping of fields, the stage of designation, and assessment of
a mixture are separate questions. No biological claims are inferred. -/

inductive Stage where | grass | youngGrain | thirdReached
  deriving DecidableEq

/-- Samuel bar Abba's question about two fields. Compare their positions
on the two sides of a crop-year boundary, not their absolute liability.
Rabbi Zeira's one-third criterion supplies the tithing distinction. -/
def breadClass (s : Stage) := s ≠ .grass
def titheClass (p : Person) (s : Stage) := p = «rav-zera» ∧ s = .thirdReached

def same (classify : Stage → Prop) (x y : Stage) := classify x ↔ classify y

theorem both_tests (x y : Stage) :
    (same breadClass x y ∧ same (titheClass «rav-zera») x y) ↔ x = y := by
  cases x <;> cases y <;> simp [same,breadClass,titheClass]

theorem incomparable :
    (∃ a b, same breadClass a b ∧ ¬ same (titheClass «rav-zera») a b) ∧
    (∃ a b, same (titheClass «rav-zera») a b ∧ ¬ same breadClass a b) := by
  refine ⟨⟨.youngGrain,.thirdReached,?_⟩,⟨.grass,.youngGrain,?_⟩⟩ <;>
    simp [same,breadClass,titheClass]

theorem intermediate_unique (s : Stage) :
    (same breadClass .thirdReached s ∧ same (titheClass «rav-zera») s .grass) ↔
     s = .youngGrain := by
  cases s <;> simp [same,breadClass,titheClass]

/-- SOURCE: 1:3:13. Dough made of tevel. Distinguish the two directed
obligations. The report through Samuel bar Martha expressly establishes
the first, while the passage gives a separate argument for the converse. -/
structure Cross where
  heaveFromChallah : Bool
  challahFromHeave : Bool

def transmitted (via origin : Person) (c : Cross) : Prop :=
  via = «rebbi-samuel-b-martha» ∧ origin = «rav» ∧ c.heaveFromChallah

theorem converse_requires_more :
    ∀ b : Bool, ∃ c, transmitted «rebbi-samuel-b-martha» «rav» c ∧ c.challahFromHeave = b := by
  intro b
  exact ⟨⟨true,b⟩,⟨rfl,rfl,rfl⟩,rfl⟩

/-- SOURCE: 3:1:5–8. Keep the question of when one may set aside
a portion distinct from when the conditional designation takes effect. -/
def beginning (p : Person) (water t : Nat) : Prop :=
  p = «rabbi-yochanan-b-napacha» ∧ water ≤ t

def completeDough (p : Person) (cut t : Nat) : Prop :=
  p = «rebbi-mattaniah» ∧ cut ≤ t

theorem dough_not_baking (cut baked : Nat) :
    (∃ t, completeDough «rebbi-mattaniah» cut t ∧ t < baked) ↔ cut < baked := by
  constructor
  · rintro ⟨_,⟨_,h⟩,k⟩
    omega
  · intro h
    exact ⟨cut,⟨rfl,Nat.le_refl _⟩,h⟩

theorem earlier_designation (water mass cut : Nat) :
    (∃ t u, beginning «rabbi-yochanan-b-napacha» water t ∧ t < mass ∧
       mass ≤ u ∧ ¬ completeDough «rebbi-mattaniah» cut u) ↔
    water < mass ∧ mass < cut := by
  constructor
  · rintro ⟨t,u,h,k,l,m⟩
    simp [beginning,completeDough] at *
    omega
  · intro h
    exact ⟨water,mass,⟨rfl,Nat.le_refl _⟩,h.1,Nat.le_refl _,
      fun f => (Nat.not_le.mpr h.2) f.2⟩

/-- DISPUTE: validity after the fact for one qab and permission
to act initially are different statements. Even requiring a permitted
act to be valid does not force the reverse implication. -/
structure Practice where
  valid : Bool
  permitted : Bool
  sound : permitted = true → valid = true

def retrospective (p : Person) (c : Practice) : Prop :=
  p = «rabbi-akiva» ∧ c.valid

theorem prospective_open (b : Bool) :
    ∃ c, retrospective «rabbi-akiva» c ∧ c.permitted = b := by
  exact ⟨⟨true,b,fun _ => rfl⟩,⟨rfl,rfl⟩,rfl⟩

/-- SOURCE: 3:1:7. No outside supply. A designated portion and the
rest of the mixture are measured in the same units. "One in 101"
counts the portion itself in the total. -/
def internal (p : Person) (portion rest : Nat) : Prop :=
  p = «rabbi-elazar-b-arakh» ∧ 0 < portion ∧ 101 * portion ≤ rest + portion

theorem exact_ratio (portion rest : Nat) (positive : 0 < portion) :
    internal «rabbi-elazar-b-arakh» portion rest ↔ 100 * portion ≤ rest := by
  simp [internal,positive]
  omega

theorem largest_supported (total portion : Nat) (within : portion ≤ total) :
    internal «rabbi-elazar-b-arakh» portion (total - portion) ↔
      0 < portion ∧ portion ≤ total / 101 := by
  simp [internal]
  omega

/-- A distinction suggested in Rabbi Jonah's report. This tests only
the quantitative premise of the analogy to the instruction given to
the priestly women, not the legal sufficiency of the analogy. -/
def quantityDefense (reporter : Person) (portion first second : Nat) : Prop :=
  reporter = «rabbi-yonah» ∧ 100 * portion ≤ first ∧ second < 100 * portion

theorem separating_quantity (a b : Nat) :
    (∃ p, quantityDefense «rabbi-yonah» p a b ∧
      internal «rabbi-elazar-b-arakh» p a ∧ ¬ internal «rabbi-elazar-b-arakh» p b) ↔
      b / 100 < a / 100 := by
  constructor
  · rintro ⟨p,⟨_,h,k⟩,_⟩
    omega
  · intro h
    refine ⟨b / 100 + 1,?_⟩
    simp [quantityDefense,internal]
    omega

end Talmud.DoughStages
