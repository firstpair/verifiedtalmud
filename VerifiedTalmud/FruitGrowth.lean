import VerifiedTalmud.Catalog

namespace Talmud.FruitGrowth
open Catalog

/- SOURCE: Jerusalem Bikkurim 2:2:6–10. Paragraph 8 distinguishes
mixtures from new growth and second tithe from first fruits. Paragraph
10 preserves different ways of reconciling the growth texts.
MODELING: A burden here is only the cited Jerusalem restriction. For
a mixture, assess the bulk after lifting where possible. Track any
lifted portion separately. The quantitative model counts equal seah
portions in a case with exactly one lifted, never a dilution threshold. -/

inductive Kind where | tithe | firstFruits deriving DecidableEq
inductive Form where | mixture | growth deriving DecidableEq

def liftable (k : Kind) := k = .firstFruits

def burden (p : Person) (k : Kind) (f : Form) :=
  p = «shimon-bar-yochai» ∧ f = .mixture ∧ ¬ liftable k

theorem distinctKinds (f : Form) :
    (¬ (burden «shimon-bar-yochai» .tithe f ↔
        burden «shimon-bar-yochai» .firstFruits f)) ↔ f = .mixture := by
  cases f <;> simp [burden, liftable]

theorem distinctForms (k : Kind) :
    (¬ (burden «shimon-bar-yochai» k .mixture ↔
        burden «shimon-bar-yochai» k .growth)) ↔ k = .tithe := by
  cases k <;> simp [burden, liftable]

-- The rabbis require all portions. Shimon requires the lifted one.
def retained (authority : Person) (total index : Nat) :=
  authority = «shimon-bar-yochai» ∧ index < total ∧ index = 0

theorem disagreement (n : Nat) (pos : 0 < n) :
    (∀ i, i < n → retained «shimon-bar-yochai» n i) ↔ n = 1 := by
  simp only [retained, eq_self, true_and]
  constructor
  · intro h
    have := h 1
    omega
  · intro h i hi
    omega

theorem remainderIndex (n i : Nat) :
    (i+1 < n ∧ ¬ retained «shimon-bar-yochai» n (i+1)) ↔ i < n-1 := by
  simp [retained]
  omega

-- These are alternative readings. Do not infer a speaker for each
-- claim on the split-subject reading.
structure Status where
  needsWalls : Prop
  outsiderMayEat : Prop

def distinction (a b source : Person) (s : Status) :=
  a = «rabbi-yirmeyah» ∧ b = «rabbi-ammi» ∧ source = «rabbi-shimon-b-lakish» ∧
  s.needsWalls ∧ s.outsiderMayEat

def speakerReading (dissenter : Person) (rabbisRestrict dissenterRestricts : Prop) :=
  dissenter = «shimon-bar-yochai» ∧
  rabbisRestrict ∧ ¬ dissenterRestricts

theorem noUniformReading (s : Status)
    (h : distinction «rabbi-yirmeyah» «rabbi-ammi» «rabbi-shimon-b-lakish» s) :
    ¬ (s.needsWalls ↔ ¬ s.outsiderMayEat) := by
  obtain ⟨_,_,_,w,e⟩ := h
  exact fun k => k.mp w e

-- Hypothetically extend each explanation to a two-by-two table by
-- holding its unmentioned dimension constant. Neither speaker is here
-- credited with any of the extra cells of that extension.
inductive Topic where | walls | outsider deriving DecidableEq
inductive Voice where | majority | dissenter deriving DecidableEq

def byTopic (s : Status) : Topic → Prop
  | .walls => s.needsWalls
  | .outsider => ¬ s.outsiderMayEat

def byVoice (r d : Prop) : Voice → Prop
  | .majority => r
  | .dissenter => d

theorem agreementCells (s : Status) (r d : Prop)
    (topics : distinction «rabbi-yirmeyah» «rabbi-ammi» «rabbi-shimon-b-lakish» s)
    (voices : speakerReading «shimon-bar-yochai» r d) (t : Topic) (v : Voice) :
    (byTopic s t ↔ byVoice r d v) ↔ (t = .walls ↔ v = .majority) := by
  obtain ⟨_,_,_,w,e⟩ := topics
  obtain ⟨_,h,hd⟩ := voices
  cases t <;> cases v <;> simp [byTopic,byVoice,w,e,h,hd]

end Talmud.FruitGrowth
