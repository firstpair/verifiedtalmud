import VerifiedTalmud.Catalog
/-! Taanit 6b:8–14. The Gemara resolves three apparent conflicts by
varying omitted conditions. MODEL: test whether a classification can
factor through a proposed observation. No claim of scientific validity.
The identities of the two cloud types follow the supplied English. -/
namespace Talmud.RainEvidence
open Catalog

def reconcile {α : Type} (x y : α) (left right : Bool) :=
  ∃ f : α → Bool, f x = left ∧ f y = right

theorem distinguish {α : Type} (x y : α) (a b : Bool) :
    reconcile x y a b ↔ (x = y → a = b) := by
  classical
  constructor
  · rintro ⟨f,h,k⟩ rfl; exact h.symm.trans k
  · intro h
    refine ⟨fun z => if z = x then a else b,by simp,?_⟩
    by_cases e : y = x
    · simp [e,h e.symm]
    · simp [e]

-- Compare a morning with thin clouds to one with thick cloud cover.
def morning (p : Person) (heavy substantial : Bool) :=
  (p = «rav-yehuda-bar-yitzhak» ∧ heavy = false ∧ substantial = false) ∨
  (p = «rav-pappa» ∧ heavy ∧ substantial)

theorem clouds {α : Type} (obs : Bool → α) (x y a b : Bool)
    (l : morning «rav-yehuda-bar-yitzhak» x a) (r : morning «rav-pappa» y b) :
    reconcile (obs x) (obs y) a b ↔ obs false ≠ obs true := by
  simp [morning,show «rav-yehuda-bar-yitzhak» ≠ «rav-pappa» by decide,
    show «rav-pappa» ≠ «rav-yehuda-bar-yitzhak» by decide] at l r
  rcases l with ⟨rfl,rfl⟩; rcases r with ⟨rfl,rfl⟩; simp [distinguish]

def tevet (p : Person) (wet : Bool) :=
  (p = «rav-yehudah-b-yechezkel» ∧ wet = false) ∨ (p = «rav-chisda» ∧ wet)
def resolved (f : Bool → Bool) :=
  tevet «rav-yehudah-b-yechezkel» (f true) ∧ tevet «rav-chisda» (f false)

theorem need_prior (a b : Bool) :
    (∃ f : Bool → Bool, tevet «rav-yehudah-b-yechezkel» (f a) ∧ tevet «rav-chisda» (f b)) ↔
      a ≠ b := by
  simp [tevet,show «rav-yehudah-b-yechezkel» ≠ «rav-chisda» by decide,
    show «rav-chisda» ≠ «rav-yehudah-b-yechezkel» by decide]
  exact (distinguish a b false true).trans (by simp)

theorem earlier_rain (f : Bool → Bool) :
    resolved f ↔ ∀ prior, f prior = !prior := by
  simp [resolved,tevet,Bool.forall_bool,and_comm,
    show «rav-yehudah-b-yechezkel» ≠ «rav-chisda» by decide,
    show «rav-chisda» ≠ «rav-yehudah-b-yechezkel» by decide]

-- Two regions. The second receives no rain. Hold that absence fixed
-- and encode only whether the first region benefits from its rain.
def contrast (reporter authority : Person) (good : Bool) :=
  reporter = «rav-yehudah-b-yechezkel» ∧ authority = «rav» ∧ good = false
def localBenefit (p : Person) (good : Bool) := p = «rav-chisda» ∧ good
def consistent (a b : Nat) (f : Nat → Bool) :=
  localBenefit «rav-chisda» (f a) ∧ contrast «rav-yehudah-b-yechezkel» «rav» (f b)

theorem amount_matters (a b : Nat) :
    (∃ f : Nat → Bool, localBenefit «rav-chisda» (f a) ∧
        contrast «rav-yehudah-b-yechezkel» «rav» (f b)) ↔ a ≠ b := by
  simp only [localBenefit,contrast,true_and]
  exact (distinguish a b true false).trans (by simp)

theorem no_monotone (a b : Nat) (h : a ≤ b) (f : Nat → Bool) (e : consistent a b f) :
    ¬ (∀ x y, x ≤ y → f x = true → f y = true) := by
  intro t
  have u := t _ _ h e.1.2
  rw [e.2.2.2] at u; contradiction

theorem upper_limit (a b cap : Nat) (ha : 0 < a) (hb : 0 < b) :
    consistent a b (fun amount => decide (0 < amount ∧ amount ≤ cap)) ↔ a ≤ cap ∧ cap < b := by
  simp [consistent,localBenefit,contrast,ha,hb]

theorem possible_limits (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (∃ cap : Nat, consistent a b (fun amount => decide (0 < amount ∧ amount ≤ cap))) ↔
      a < b := by
  simp only [upper_limit a b _ ha hb]
  constructor
  · rintro ⟨_,h,k⟩; omega
  · intro h; exact ⟨a,Nat.le_refl _,h⟩
end Talmud.RainEvidence
