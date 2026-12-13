import VerifiedTalmud.Catalog

namespace Talmud.FruitRipening
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Maasrot 1:2:3,7,12–13. Formal distinctions
between signs of maturity. Observations are abstract inputs, with
no botanical law or recommendation about agricultural practice. -/

inductive GrapeReading where | namedStage | visible
  deriving DecidableEq

def witnesses : GrapeReading → List Person
  | .namedStage => [«rav-zera»]
  | .visible => [«rebbi-ayvu-b-naggari», «rebbi-tanhum-b-ilai», «rebbi-nahum-b-simai»]

/-- On the conjunctive reading of והוא, the second report requires
visible seeds in addition to reaching the named stage. Assume each
sign persists once observed. -/
def grape (v : GrapeReading) (stage seeds day : Nat) :=
  stage ≤ day ∧ (v = .namedStage ∨ seeds ≤ day)

theorem seed_visibility (v : GrapeReading)
    (att : witnesses v = [«rebbi-ayvu-b-naggari», «rebbi-tanhum-b-ilai», «rebbi-nahum-b-simai»])
    (stage seeds t : Nat) :
    (grape .namedStage stage seeds t ∧ ¬ grape v stage seeds t) ↔
      stage ≤ t ∧ t < seeds := by
  cases v <;> simp [witnesses,grape,«rav-zera»,«rebbi-ayvu-b-naggari»] at *
  omega

theorem indistinguishable_reports (v : GrapeReading) (att : «rebbi-nahum-b-simai» ∈ witnesses v)
    (a b : Nat) : (∀ t, grape .namedStage a b t ↔ grape v a b t) ↔ b ≤ a := by
  cases v <;> simp [witnesses,«rav-zera»,«rebbi-nahum-b-simai»,grape] at *
  exact ⟨fun h => h a (Nat.le_refl _), fun h _ e => Nat.le_trans h e⟩

/-- The half measure in the second pomegranate report is left
unitless. The local translation supplies juice as the referent. -/
inductive Pomegranate where | softness | half
  deriving DecidableEq

def transmitter : Pomegranate → Person
  | .softness => «rav-zera»
  | .half => «rabbi-yehudah-b-pazi»

def ready (v : Pomegranate) (soft : Bool) (part whole : Nat) : Prop :=
  match v with
  | .softness => soft
  | .half => whole ≤ 2 * part

theorem threshold_step (v : Pomegranate) (h : transmitter v = «rabbi-yehudah-b-pazi»)
    (soft : Bool) (part whole : Nat) :
    (¬ ready v soft part whole ∧ ready v soft (part+1) whole) ↔
    whole = 2 * part + 1 ∨ whole = 2 * part + 2 := by
  cases v <;> simp [transmitter,«rav-zera»,«rabbi-yehudah-b-pazi»,ready] at *
  omega

/-- Rabbi Ḥanina's objection allows a visible patch to have another
cause. Record two candidate sources without making a biological claim. -/
inductive WhiteSign where | patches | liquid
  deriving DecidableEq

def teacher : WhiteSign → Person
  | .patches => «rabbi-hanina-b-pappa»
  | .liquid => «shimon-bar-yochai»

structure WhiteFruit where
  flesh : Bool
  other : Bool
  water : Bool

def seen (v : WhiteSign) (x : WhiteFruit) : Prop :=
  match v with
  | .patches => x.flesh ∨ x.other
  | .liquid => x.water

theorem misleading_patch (v : WhiteSign) (h : teacher v = «rabbi-hanina-b-pappa»)
    (x : WhiteFruit) :
    (seen v x ∧ x.flesh = false) ↔ x.other ∧ x.flesh = false := by
  cases v <;> simp [teacher,«rabbi-hanina-b-pappa»,«shimon-bar-yochai»,seen] at *
  grind

theorem no_identification (v w : WhiteSign) (a : teacher v = «rabbi-hanina-b-pappa»)
    (b : teacher w = «shimon-bar-yochai») (liquid : Bool) :
    ∃ x y, seen v x ∧ seen v y ∧ (seen w x ↔ liquid) ∧ (seen w y ↔ liquid) ∧
      x.flesh ≠ y.flesh := by
  cases v <;> cases w <;> simp [teacher,«rabbi-hanina-b-pappa»,«shimon-bar-yochai»] at a b
  exact ⟨⟨true,false,liquid⟩,⟨false,true,liquid⟩,Or.inl rfl,Or.inr rfl,Iff.rfl,Iff.rfl,by decide +revert⟩

/-- 1:2:13. Replace "most" by strict majority in a shared scale.
Compare a pooled sample against a requirement on each of two units. -/
inductive Level where | pooled | individual
  deriving DecidableEq

def voice : Level → Person
  | .pooled => «rabbi-shmuel-b-nahmani»
  | .individual => «rabbi-yonah»

def passes (v : Level) (a x b y : Nat) : Prop :=
  match v with
  | .pooled => x + y < a + b
  | .individual => x < a ∧ y < b

theorem each_implies_pool (v : Level) (h : voice v = «rabbi-yonah») (a x b y : Nat)
    (each : passes v a x b y) : passes .pooled a x b y := by
  cases v <;> simp [voice,«rabbi-shmuel-b-nahmani»,«rabbi-yonah»,passes] at *
  omega

theorem compensating_excess (v : Level) (h : voice v = «rabbi-shmuel-b-nahmani»)
    (a x b y : Nat) (oneFails : a ≤ x) :
    (passes v a x b y ∧ ¬ passes .individual a x b y) ↔ x - a < b - y := by
  cases v <;> simp [voice,«rabbi-shmuel-b-nahmani»,«rabbi-yonah»,passes] at *
  omega

theorem indistinguishable_totals (k : Nat) (pos : 0 < k) :
    passes .individual (3*k) k (3*k) k ∧
    ¬ passes .individual (2*k) (2*k) (4*k) 0 ∧
    (3*k + 3*k, k + k) = (2*k + 4*k, 2*k + 0) := by
  simp [passes]
  omega

end Talmud.FruitRipening
