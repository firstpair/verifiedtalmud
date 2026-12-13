import VerifiedTalmud.Catalog
import VerifiedTalmud.Garment

/-!
# Three marriage contracts

SOURCE: Mishnah Ketubot 10:4, also Bavli Ketubot 93a:3–4 (Goldschmidt)
and Yerushalmi Ketubot 10:4:1 (Schwab). Three claims with equal priority
are for 100, 200 and 300 silver dinars. Each row gives the awards in that
order. A gold dinar is worth 25 silver dinars. Use thirds of a silver dinar
throughout, so the smallest estate can be divided exactly.

DISPUTE: The Mishnah gives no speaker here. The baraita at Ketubot 93a:16
assigns the table to Rabbi Natan and records equal division from Rabbi
Yehuda HaNasi. Only these three estates are compared. Equal thirds never
exceed any contract here. We omit the separate partnership question and
the explanations involving waivers or installments at 93a:6–15.

MODELING: The pairwise test below follows R. J. Aumann and M. Maschler,
"Game theoretic analysis of a bankruptcy problem from the Talmud" (1985),
https://doi.org/10.1016/0022-0531(85)90102-4. It checks a modern
reconstruction against the figures. It makes no claim about a speaker's
reasoning. We prove uniqueness for any three claims on a fixed integer
scale. Existence on that scale is proved only for the three examples.
-/

namespace Talmud.Ketubot

structure Triple where
  first : Nat
  second : Nat
  third : Nat
  deriving Repr, DecidableEq

def Triple.total (x : Triple) : Nat := x.first + x.second + x.third

def claims : Triple := ⟨300, 600, 900⟩

inductive Estate
  | hundred | twoHundred | threeHundred
  deriving DecidableEq, Repr

def Estate.value : Estate → Nat
  | .hundred => 300
  | .twoHundred => 600
  | .threeHundred => 900

def mishnah : Estate → Triple
  | .hundred => ⟨100, 100, 100⟩
  | .twoHundred => ⟨150, 225, 225⟩
  | .threeHundred => ⟨150, 300, 450⟩

inductive Rule
  | table | equal
  deriving DecidableEq, Repr

def Rule.speaker : Rule → Person
  | .table => Catalog.«rabbi-natan-habavli»
  | .equal => Catalog.«rabi»

def Rule.awards (r : Rule) (e : Estate) : Triple :=
  match r with
  | .table => mishnah e
  | .equal => ⟨e.value / 3, e.value / 3, e.value / 3⟩

def Feasible (c : Triple) (amount : Nat) (x : Triple) : Prop :=
  x.total = amount ∧ x.first ≤ c.first ∧ x.second ≤ c.second ∧ x.third ≤ c.third

theorem conservation (r : Rule) (e : Estate) :
    Feasible claims e.value (r.awards e) := by
  cases r <;> cases e <;> unfold Feasible <;> decide

/-- Identify the speaker by whether the awards differ in a given case. -/
theorem unequal_iff (p : Person) (e : Estate) :
    (∃ r : Rule, r.speaker = p ∧ (r.awards e).first ≠ (r.awards e).third) ↔
      p = Catalog.«rabbi-natan-habavli» ∧ e ≠ .hundred := by
  constructor
  · rintro ⟨r, rfl, h⟩
    cases r
    · exact ⟨rfl, by rintro rfl; exact h rfl⟩
    · exact absurd rfl h
  · rintro ⟨rfl, h⟩
    refine ⟨.table, rfl, ?_⟩
    cases e
    · exact absurd rfl h
    · decide
    · decide

theorem agreement_iff (r s : Rule)
    (hn : r.speaker = Catalog.«rabbi-natan-habavli»)
    (hy : s.speaker = Catalog.«rabi») (e : Estate) :
    r.awards e = s.awards e ↔ e = .hundred := by
  cases r <;> cases s <;> first | contradiction | (cases e <;> decide)

/-- Awards in the contract ratio 1, 2, 3 occur in only one row. -/
theorem proportional_iff (e : Estate) :
    ((mishnah e).second = 2 * (mishnah e).first ∧
     (mishnah e).third = 3 * (mishnah e).first) ↔ e = .threeHundred := by
  cases e <;> decide

/-- Pool two awards x and y. With claims a and b, the second claimant
concedes (x+y)-b to the first and vice versa. Compare the increments
above those concessions by cross-addition. Nat subtraction floors at zero. -/
def Balanced (a b x y : Nat) : Prop :=
  x + (x + y - a) = y + (x + y - b)

/-- Cap either claim at the pool before applying the two-person model.
Garment.award counts half-units, hence the factors of two. -/
theorem garment_test (a b x y : Nat) (hx : x ≤ a) (hy : y ≤ b) :
    Balanced a b x y ↔
      2 * x = BavaMetzia.Garment.award (x+y) (min a (x+y)) (min b (x+y)) ∧
      2 * y = BavaMetzia.Garment.award (x+y) (min b (x+y)) (min a (x+y)) := by
  have h : BavaMetzia.Garment.Covered (x+y) (min a (x+y)) (min b (x+y)) :=
    ⟨by omega, by omega, by omega⟩
  rw [← BavaMetzia.Garment.unique_split h (2*x) (2*y)]
  unfold Balanced
  omega

def Consistent (c x : Triple) : Prop :=
  Balanced c.first c.second x.first x.second ∧
  Balanced c.first c.third x.first x.third ∧
  Balanced c.second c.third x.second x.third

theorem pairwise (e : Estate) : Consistent claims (mishnah e) := by
  cases e <;> unfold Consistent Balanced <;> decide

/-- For fixed claims, one person's award cannot strictly increase while
the other's strictly decreases between two balanced divisions. -/
theorem no_crossing {a b x y u v : Nat}
    (h : Balanced a b x y) (k : Balanced a b u v) :
    (x ≤ u ∧ y ≤ v) ∨ (u ≤ x ∧ v ≤ y) := by
  unfold Balanced at *
  omega

theorem unique_three (c x y : Triple)
    (h : Consistent c x) (k : Consistent c y) (ht : x.total = y.total) :
    x = y := by
  have h₁ := no_crossing h.1 k.1
  have h₂ := no_crossing h.2.1 k.2.1
  have h₃ := no_crossing h.2.2 k.2.2
  unfold Triple.total at ht
  have ha : x.first = y.first := by omega
  have hb : x.second = y.second := by omega
  have hc : x.third = y.third := by omega
  cases x; cases y
  congr 1

theorem reconstruct (e : Estate) (x : Triple) :
    (Feasible claims e.value x ∧ Consistent claims x) ↔ x = mishnah e := by
  have h : Feasible claims e.value (mishnah e) := conservation .table e
  constructor
  · rintro ⟨f, k⟩
    exact unique_three claims x _ k (pairwise e) (f.1.trans h.1.symm)
  · rintro rfl
    exact ⟨h, pairwise e⟩

end Talmud.Ketubot
