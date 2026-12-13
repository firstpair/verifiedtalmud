import VerifiedTalmud.Catalog

/-!
# Sabbath boundaries, Mishnah Eruvin 4:7–9 and Bavli Eruvin 49b, 51a–b

Three independent comparisons follow. The traveler must first be eligible
and the place suitable. Geometry alone cannot validate a declaration.
MODELING: positions in whole cubits, inclusive limits, a point of residence
and unobstructed terrain. No allowance for the size of a residence, towns,
topography, or a route leaving the permitted region. Distances below bound
displacement, never the cumulative length of a person's movements.
-/

namespace Talmud.Boundaries
open Catalog

/-! ## Specifying the trunk, Mishnah 4:7 -/

/-- A straight road from zero to home with the resting point in between.
Both legs must lie within the same boundary centered at the resting point. -/
def via (radius home base : Nat) : Prop :=
  base ≤ home ∧ base ≤ radius ∧ home ≤ base + radius

theorem precise_reach (radius home : Nat) :
    (∃ base, via radius home base) ↔ home ≤ 2 * radius := by
  constructor
  · rintro ⟨base, h⟩
    unfold via at h
    omega
  · intro h
    refine ⟨home / 2, ?_⟩
    unfold via
    omega

theorem unique_midpoint (radius base : Nat) :
    via radius (2 * radius) base ↔ base = radius := by
  unfold via
  omega

theorem trunk_example (base : Nat) : via 2000 4000 base ↔ base = 2000 :=
  unique_midpoint 2000 base

/-! ## Ambiguous location, Eruvin 49b:10–14

DISPUTE: Rav rejects even reaching the tree in this case. Shmuel allows
reaching the tree, then measures stringently from the opposite extreme.
We assume an unresolved range of possible bases wholly within reach,
without deciding which trees meet the later qualifications on 50a–b.
-/

structure Canopy where
  near : Nat
  far : Nat
  distant : 4 < near
  distinct : near < far
  reachable : far ≤ 2000

/-- Shmuel's forward limit on the same road. Only for destinations at the tree or beyond it,
not a statement of how far Rav allows movement around the starting point. -/
def underTree (authority : Person) (c : Canopy) (home : Nat) : Prop :=
  authority = «shmuel-(amora)» ∧ c.near ≤ home ∧
  ∀ base, c.near ≤ base → base ≤ c.far → home ≤ base + 2000

theorem opposite_edge (c : Canopy) (home : Nat) :
    underTree «shmuel-(amora)» c home ↔ c.near ≤ home ∧ home ≤ c.near + 2000 := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2 c.near (Nat.le_refl _) (Nat.le_of_lt c.distinct)⟩
  · exact fun h => ⟨rfl, h.1, fun _ hn _ => Nat.le_trans h.2 (Nat.add_le_add_right hn _)⟩

theorem tree_disagreement (c : Canopy) :
    underTree «shmuel-(amora)» c c.far ∧ ¬ underTree «rav» c c.far := by
  have := c.reachable
  have hd := c.distinct
  exact ⟨(opposite_edge c _).mpr (by omega), fun h =>
    (by decide : «rav» ≠ «shmuel-(amora)») h.1⟩

theorem uncertain_shortfall (c : Canopy) (home : Nat) :
    underTree «shmuel-(amora)» c home ↔
    c.near ≤ home ∧ home + (c.far - c.near) ≤ c.far + 2000 := by
  rw [opposite_edge]
  have := c.distinct
  omega

theorem ambiguous_cannot_reach_four_thousand (c : Canopy) :
    ¬ underTree «shmuel-(amora)» c 4000 := by
  rw [opposite_edge]
  have := c.distinct
  have := c.reachable
  omega

example : Canopy := ⟨1980, 2000, by decide, by decide, by decide⟩

/-! ## A circle or a square, Mishnah 4:8

The coordinates are absolute displacements along two perpendicular axes.
The radius is generalized from 2,000 to expose the geometric invariant.
-/

inductive Shape | circle | square
  deriving DecidableEq

def authority : Shape → Option Person
  | .circle => some «rabbi-hanina-b-antigonos»
  | .square => none  -- the collective Sages

def within (s : Shape) (r x y : Nat) : Prop :=
  match s with
  | .circle => x * x + y * y ≤ r * r
  | .square => x ≤ r ∧ y ≤ r

private theorem square_bound (x r : Nat) (h : x * x ≤ r * r) : x ≤ r := by
  apply Nat.le_of_not_gt
  intro hgt
  exact Nat.not_lt_of_ge h (Nat.mul_self_lt_mul_self hgt)

theorem disk_subset (s : Shape) (r x y : Nat)
    (h : authority s = some «rabbi-hanina-b-antigonos») (inside : within s r x y) :
    within .square r x y := by
  cases s with
  | square => contradiction
  | circle =>
    change x * x + y * y ≤ r * r at inside
    exact ⟨square_bound _ _ (by omega), square_bound _ _ (by omega)⟩

theorem axis_agreement (s : Shape) (r x : Nat) :
    within s r x 0 ↔ x ≤ r := by
  cases s with
  | circle =>
    simp only [within, Nat.mul_zero, Nat.add_zero]
    exact ⟨square_bound _ _, Nat.mul_self_le_mul_self⟩
  | square => exact ⟨And.left, fun h => ⟨h, Nat.zero_le _⟩⟩

theorem corner_gain (r : Nat) (hp : 0 < r) (s : Shape) :
    within s r r r ↔ authority s ≠ some «rabbi-hanina-b-antigonos» := by
  cases s with
  | circle =>
    have h := Nat.mul_pos hp hp
    exact iff_of_false (fun hc => by change r * r + r * r ≤ r * r at hc; omega)
      (fun hn => hn rfl)
  | square => exact ⟨fun _ => by decide, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

/-- Exact diagonal cutoff on the whole-cubit grid, without a rounded
approximation for the square root of two. -/
theorem diagonal_cutoff (s : Shape) (d : Nat)
    (h : authority s = some «rabbi-hanina-b-antigonos») :
    within s 2000 d d ↔ d ≤ 1414 := by
  cases s with
  | square => contradiction
  | circle =>
    change d * d + d * d ≤ 2000 * 2000 ↔ d ≤ 1414
    constructor
    · intro hin
      apply Nat.le_of_not_gt
      intro hlarge
      have hsq := Nat.mul_self_le_mul_self (show 1415 ≤ d by omega)
      omega
    · intro hd
      have hsq := Nat.mul_self_le_mul_self hd
      omega

/-! ## Who may rely on a declaration without bread?

DISPUTE: Rav Nahman and Rav Hisda locate the disagreement between Rabbi
Meir and Rabbi Yehuda differently (51a:18–51b:7). Poor and wealthy are
case classifications in the passage. A traveler may count as poor (51b:11).
-/

inductive Status | poor | wealthy
  deriving DecidableEq
inductive Site | here | elsewhere
  deriving DecidableEq
inductive Reading | nahman | hisda
  deriving DecidableEq
inductive View | meir | yehuda
  deriving DecidableEq

def interpreter : Reading → Person
  | .nahman => «rav-nachman-b-yaakov»
  | .hisda => «rav-chisda»

def teacher : View → Person
  | .meir => .meir
  | .yehuda => .yehuda

/-- SOURCE: elsewhere means an otherwise eligible and precisely identified
place. Here means that the person is present at the chosen place. -/
def eligible (r : Reading) (v : View) (status : Status) (site : Site) : Prop :=
  status = .poor ∨ match r with
    | .nahman => site = .here ∧ v = .yehuda
    | .hisda => site = .here ∨ v = .yehuda

theorem dispute_location (r : Reading) (status : Status) (site : Site)
    (m y : View) (hm : teacher m = Person.meir) (hy : teacher y = Person.yehuda) :
    (eligible r y status site ∧ ¬ eligible r m status site) ↔
    status = .wealthy ∧
      ((interpreter r = «rav-nachman-b-yaakov» ∧ site = .here) ∨
       (interpreter r = «rav-chisda» ∧ site = .elsewhere)) := by
  have hm' : m = .meir := by cases m <;> first | rfl | contradiction
  have hy' : y = .yehuda := by cases y <;> first | rfl | contradiction
  subst m y
  have ne : «rav-nachman-b-yaakov» ≠ «rav-chisda» := by decide
  cases r <;> cases status <;> cases site <;> simp [eligible, interpreter, ne, Ne.symm ne]

/-- The disputed case in Mishnah 4:9 has the same two positions on
either interpretation, although the location to which it applies changes. -/
def disputedSite : Reading → Site
  | .nahman => .here
  | .hisda => .elsewhere

theorem disputed_case (r : Reading) (status : Status) (m y : View)
    (hm : teacher m = Person.meir) (hy : teacher y = Person.yehuda) :
    (eligible r m status (disputedSite r) ↔ status = .poor) ∧
    eligible r y status (disputedSite r) := by
  have hm' : m = .meir := by cases m <;> first | rfl | contradiction
  have hy' : y = .yehuda := by cases y <;> first | rfl | contradiction
  subst m y
  cases r <;> simp [eligible, disputedSite]

theorem robust_eligibility (v : View) (status : Status) (site : Site) :
    (∀ r, eligible r v status site) ↔
      status = .poor ∨ (site = .here ∧ teacher v = Person.yehuda) := by
  have named : teacher v = Person.yehuda ↔ v = .yehuda := by
    cases v
    · exact iff_of_false (by decide) (by decide)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [named]
  refine ⟨fun h => h .nahman, ?_⟩
  rintro (h | ⟨hs, hv⟩) r
  · exact Or.inl h
  · cases r
    · exact Or.inr ⟨hs, hv⟩
    · exact Or.inr (Or.inl hs)

/-- In 51b:6–7 the baraita compares the two teachers for a wealthy person
present in person, providing a test of the two readings. -/
theorem baraita_selects_nahman (r : Reading) :
    (eligible r .yehuda .wealthy .here ∧ ¬ eligible r .meir .wealthy .here) ↔
      interpreter r = «rav-nachman-b-yaakov» := by
  rw [dispute_location r .wealthy .here .meir .yehuda rfl rfl]
  simp

end Talmud.Boundaries
