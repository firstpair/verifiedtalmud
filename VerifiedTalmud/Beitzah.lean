import VerifiedTalmud.Catalog

/-!
# Festival travel limits in Beitzah 37b–40a and Jerusalem Beitzah 5:7–8

MODELING: Integer coordinates on a straight road, increasing northward.
An inclusive radius gives the allowed destinations of a person or item.
The item restriction and the carrier's own limit are independent tests.
We assume an accessible starting point, no intervening obstacles and
no other restriction. This is a comparison of positions in the texts.
-/

namespace Talmud.Beitzah
open Catalog

def within (r : Nat) (center x : Int) : Prop :=
  center - r ≤ x ∧ x ≤ center + r

def shared (r : Nat) (a b x : Int) : Prop := within r a x ∧ within r b x

/-- Opposite eruv placements. In either direction the other borrower
sets the tighter limit (37b:5–7). -/
theorem robe_interval (r north south : Nat) (x : Int) :
    shared r north (-(south : Int)) x ↔
      (north : Int) - r ≤ x ∧ x ≤ (r : Int) - south := by
  unfold shared within
  omega

theorem robe_fixed (r north south : Nat) (hn : north ≤ r) (hs : south ≤ r) :
    (∀ x, shared r north (-(south : Int)) x ↔ x = 0) ↔
    north = r ∧ south = r := by
  simp only [robe_interval]
  constructor
  · intro h
    have left := h ((north : Int) - r)
    have right := h ((r : Int) - south)
    omega
  · rintro ⟨rfl, rfl⟩ x
    omega

theorem halfway (x : Int) :
    shared 2000 1000 (-1000) x ↔ -1000 ≤ x ∧ x ≤ 1000 := by
  unfold shared within
  omega

/-! ## The partners divide wine or an animal, 37b:8–10.
a is the partner carrying the portion, b the other partner. -/

inductive Goods where
  | wine | animal
  deriving DecidableEq

def share (speaker : Person) (g : Goods) (r : Nat) (a b x : Int) : Prop :=
  (speaker = rav ∨ speaker = «shmuel-(amora)») ∧ within r a x ∧
    ((speaker = rav ∧ g = .wine) ∨ within r b x)

theorem partnership_dispute (g : Goods) (r : Nat) (a b x : Int) :
    (share rav g r a b x ∧ ¬ share «shmuel-(amora)» g r a b x) ↔
      g = .wine ∧ within r a x ∧ ¬ within r b x := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  simp [share, ne]
  grind

theorem animal_common (r : Nat) (a b x : Int) :
    (share rav .animal r a b x ↔ shared r a b x) ∧
    (share «shmuel-(amora)» .animal r a b x ↔ shared r a b x) := by
  simp [share, shared]

theorem exclusive_point (r : Nat) (a b : Int) (different : a ≠ b) :
    ∃ x, within r a x ∧ ¬ within r b x := by
  unfold within
  by_cases h : a < b
  · exact ⟨a - r, by omega⟩
  · exact ⟨a + r, by omega⟩

theorem wine_agreement (r : Nat) (a b : Int) :
    (∀ x, share rav .wine r a b x ↔ share «shmuel-(amora)» .wine r a b x) ↔ a = b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨x, hx⟩ := exclusive_point r a b ne
    obtain ⟨yes, no⟩ := (partnership_dispute .wine r a b x).2 ⟨rfl, hx⟩
    exact no ((h x).1 yes)
  · rintro rfl x
    simp [share]
    exact Or.inr

/-! ## Produce deposited with a custodian

SOURCE: The Bavli assigns the two views. The Jerusalem Talmud names
both speakers without specifying which one took which side.
-/
inductive Rule where
  | owner | keeper
  deriving DecidableEq

def bavli (speaker : Person) (rule : Rule) : Prop :=
  (speaker = rav ∧ rule = .keeper) ∨
  (speaker = «shmuel-(amora)» ∧ rule = .owner)

def jerusalem (a b : Person) (first second : Rule) : Prop :=
  a = rav ∧ b = «shmuel-(amora)» ∧ first ≠ second

theorem attribution_open :
    jerusalem rav «shmuel-(amora)» .owner .keeper ∧
    jerusalem rav «shmuel-(amora)» .keeper .owner ∧
    ∀ a b, jerusalem rav «shmuel-(amora)» a b →
      ((a = .owner ∧ b = .keeper) ∨ (a = .keeper ∧ b = .owner)) := by
  refine ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, by decide⟩, ?_⟩
  intro a b h
  obtain ⟨_, _, ne⟩ := h
  cases a <;> cases b <;> simp_all

/-- When control stayed with the owner, the custodian rule is inapplicable. -/
def center (rule : Rule) (retained : Bool) (owner keeper : Int) : Int :=
  if retained || rule == .owner then owner else keeper

theorem deposit_agreement (a b : Rule) (hr : bavli rav a) (hs : bavli «shmuel-(amora)» b)
    (retained : Bool) (owner keeper : Int) (r : Nat) :
    (∀ x, within r (center a retained owner keeper) x ↔
          within r (center b retained owner keeper) x) ↔
    retained = true ∨ owner = keeper := by
  have ne : «shmuel-(amora)» ≠ rav := by decide
  simp [bavli, ne, Ne.symm ne] at hr hs
  subst a b
  cases retained
  · simp [center]
    constructor
    · intro h
      apply Classical.byContradiction
      intro diff
      obtain ⟨x, yes, no⟩ := exclusive_point r owner keeper diff
      exact no ((h x).2 yes)
    · rintro rfl x
      rfl
  · simp [center]

def reserved (reporter : Person) (corner : Bool) : Prop :=
  reporter = «rav-huna» ∧ corner = true

theorem corner_exception (rule : Rule) (h : bavli rav rule)
    (corner : Bool) (hc : reserved «rav-huna» corner) (owner keeper : Int) :
    center rule corner owner keeper = owner ∧ center rule false owner keeper = keeper := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  simp [bavli, ne] at h
  simp [center, hc.2, h]

/-- Rabbi Yudan offers alternatives. They are sufficient explanations
of the case, with no claim that the list is exhaustive. -/
def explains (speaker : Person) (hasKey handedOver : Bool) : Prop :=
  speaker = «rabbi-yudan» ∧ (hasKey = true ∨ handedOver = false)

theorem yudan_agreement (a b : Rule) (hj : jerusalem rav «shmuel-(amora)» a b)
    (key transfer : Bool) (h : explains «rabbi-yudan» key transfer) (owner keeper : Int) :
    center a (key || !transfer) owner keeper = owner ∧
    center b (key || !transfer) owner keeper = owner ∧ a ≠ b := by
  have k : (key || !transfer) = true := by
    rcases h.2 with h | h <;> simp [h]
  simp [center, k, hj.2.2]

theorem independent_explanations :
    explains «rabbi-yudan» true true ∧ explains «rabbi-yudan» false false ∧
    ¬ explains «rabbi-yudan» false true := by
  unfold explains
  decide

/-! ## Hospitality. The guest carries the portion. The Bavli treats
prior acquisition through a third party like a designated corner. -/

def takeHome (prior : Bool) (r : Nat) (guest host x : Int) : Prop :=
  within r guest x ∧ within r (if prior then guest else host) x

theorem gift_difference (r : Nat) (guest host x : Int) :
    (takeHome true r guest host x ∧ ¬ takeHome false r guest host x) ↔
      within r guest x ∧ ¬ within r host x := by
  simp [takeHome]
  grind

theorem guest_as_reserved (rule : Rule) (hr : bavli rav rule)
    (r : Nat) (guest host x : Int) :
    takeHome true r guest host x ↔ within r (center rule true guest host) x := by
  have h := (corner_exception rule hr true ⟨rfl, rfl⟩ guest host).1
  simp [h, takeHome]

end Talmud.Beitzah
