import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Maasrot 2:4 and Maaser Sheni 4:2

MODELING: separate the tests in each passage. Passing a necessary
condition is not a complete ruling. Monetary values use common ticks.
-/

namespace Talmud.Tithes
open Catalog
set_option autoImplicit false

/-- DISPUTE: Maasrot 2:4:4. Hold all crop and processing conditions
fixed. Count shoulder work as use of the body. The unnamed opening
view permits a single mode of work, Rabbi Yose requires all three. -/
structure Work where
  hands : Bool
  feet : Bool
  body : Bool

def mode (sage : Option Person) (w : Work) : Prop :=
  (sage = none ∧ (w.hands = true ∨ w.feet = true ∨ w.body = true)) ∨
  (sage = some «rabbi-yose-b-yehudah» ∧
    w.hands = true ∧ w.feet = true ∧ w.body = true)

theorem disagreement (w : Work) :
    (mode none w ∧ ¬ mode (some «rabbi-yose-b-yehudah») w) ↔
    (w.hands ≠ w.feet ∨ w.feet ≠ w.body) := by
  simp [mode]
  grind

theorem body_indispensable :
    ¬ ∃ test : Bool → Bool → Prop, ∀ w : Work,
      test w.hands w.feet ↔ mode (some «rabbi-yose-b-yehudah») w := by
  rintro ⟨test,h⟩
  have yes := h ⟨true,true,true⟩
  have no := h ⟨true,true,false⟩
  simp [mode] at yes no
  exact no yes

/-- DISPUTE: Maasrot 2:4:5. The first reading identifies the worker
authorized to reap. Issi applies the verse to everyone but restricts
the time. Compare the two readings only during reaping. -/
def audience (sage : Option Person) (worker : Bool) : Prop :=
  (sage = none ∧ worker = true) ∨ sage = some «issy-b-aqabiah»

def issiRule (sage : Person) (worker reaping : Bool) : Prop :=
  audience (some sage) worker ∧ reaping = true

theorem added_audience (worker : Bool) :
    (issiRule «issy-b-aqabiah» worker true ∧ ¬ audience none worker) ↔
      worker = false := by
  simp [issiRule,audience]

theorem status_alone_insufficient :
    ¬ ∃ test : Bool → Prop, ∀ w t, test w ↔ issiRule «issy-b-aqabiah» w t := by
  rintro ⟨test,h⟩
  have yes := h false true
  have no := h false false
  simp [issiRule,audience] at yes no
  exact no yes

/-- SOURCE: Maasrot 4:3:2, the teaching cited in support of Rabbi
Zeira. MODELING: monotone thresholds for grains prepared by hand,
outside the exception for returning the surplus at the threshing floor.
The count applies to each batch, with no accumulation between batches. -/
inductive Grain where
  | barley | wheat

def handLimit : Grain → Nat
  | .barley => 2
  | .wheat => 3

def withinLimit (g : Grain) (batch : Nat) : Prop := batch ≤ handLimit g

theorem grain_difference (n : Nat) :
    (withinLimit .wheat n ∧ ¬ withinLimit .barley n) ↔ n = 3 := by
  simp [withinLimit, handLimit]
  omega

theorem two_batches (g : Grain) (n : Nat) :
    (∃ a b, 0 < a ∧ 0 < b ∧ a+b = n ∧ withinLimit g a ∧ withinLimit g b ∧
      ¬ withinLimit g n) ↔ handLimit g < n ∧ n ≤ 2 * handLimit g := by
  unfold withinLimit
  constructor
  · rintro ⟨a,b,ha,hb,hn,x,y,z⟩
    omega
  · intro h
    have pos : 0 < handLimit g := by cases g <;> decide
    exact ⟨handLimit g, n - handLimit g, pos, by omega, by omega,
      Nat.le_refl _, by omega, by omega⟩

/-- SOURCE: Maaser Sheni 4:2:1–2. On the two bid patterns in the
Mishnah the owner's fifth breaks a tie in principal, but a higher
principal wins. Rabbi Avin explains why the fifth is not assured.
Generalize the additional issar to an arbitrary positive increment. -/
def ownerPreferred (owner rival : Nat) : Prop := rival ≤ owner

def possiblePayment (teacher : Person) (principal fifth amount : Nat) : Prop :=
  teacher = «rabbi-avin-(ravin)» ∧ (amount = principal ∨ amount = principal + fifth)

theorem preference_reversal (owner rival fifth : Nat) :
    (¬ ownerPreferred owner rival ∧
      (∃ low, possiblePayment «rabbi-avin-(ravin)» owner fifth low ∧ low < rival) ∧
      (∃ high, possiblePayment «rabbi-avin-(ravin)» owner fifth high ∧ rival < high)) ↔
      owner < rival ∧ rival < owner + fifth := by
  simp [ownerPreferred,possiblePayment]
  grind

/-- DISPUTE: Maaser Sheni 4:2:3. Only the exemption for small value
is modeled. Supply the calculated fifth separately, before applying
either exemption. No rounding or fraction convention is needed. -/
def exempt (reporter source : Person) (peruta principal fifth : Nat) : Prop :=
  (reporter = «rabbi-yaakov-b-idi» ∧ source = «rebbi-simai» ∧ principal < peruta) ∨
  (reporter = «rebbi-yose-b-rebbi-simon» ∧ source = «rabbi-yochanan-b-napacha» ∧
    fifth < peruta)

theorem exemption_inclusion (unit principal fifth : Nat) (h : fifth ≤ principal)
    (small : exempt «rabbi-yaakov-b-idi» «rebbi-simai» unit principal fifth) :
    exempt «rebbi-yose-b-rebbi-simon» «rabbi-yochanan-b-napacha» unit principal fifth := by
  have lo : principal < unit := by
    simp [exempt, «rabbi-yaakov-b-idi», «rebbi-yose-b-rebbi-simon»] at small
    exact small
  exact Or.inr ⟨rfl,rfl,by omega⟩

theorem threshold_gap (unit principal fifth : Nat) :
    (exempt «rebbi-yose-b-rebbi-simon» «rabbi-yochanan-b-napacha» unit principal fifth ∧
      ¬ exempt «rabbi-yaakov-b-idi» «rebbi-simai» unit principal fifth) ↔
      fifth < unit ∧ unit ≤ principal := by
  simp [exempt, «rabbi-yaakov-b-idi», «rebbi-yose-b-rebbi-simon»]

/-- SOURCE: the same discussion cites a peruta floor for acquiring
land. The comparison only tests the monetary threshold. -/
def meetsLandMinimum (source : Person) (unit price : Nat) : Prop :=
  (source = «rebbi-mana-b-tanhum» ∨ source = «rabbi-yochanan-b-napacha») ∧ unit ≤ price

theorem land_floor_comparison (unit price fifth : Nat) :
    (meetsLandMinimum «rebbi-mana-b-tanhum» unit price ↔
      ¬ exempt «rabbi-yaakov-b-idi» «rebbi-simai» unit price fifth) ∧
    (meetsLandMinimum «rabbi-yochanan-b-napacha» unit price ∧
      exempt «rebbi-yose-b-rebbi-simon» «rabbi-yochanan-b-napacha» unit price fifth ↔
      fifth < unit ∧ unit ≤ price) := by
  simp [meetsLandMinimum, exempt, «rabbi-yaakov-b-idi», «rebbi-yose-b-rebbi-simon»]
  grind

end Talmud.Tithes
