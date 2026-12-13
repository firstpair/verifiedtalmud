import VerifiedTalmud.Catalog

/-!
# Dividing a crop and partitioning land in the Jerusalem Talmud

SOURCE: Venice Jerusalem Talmud Bava Metzia 10:6:1–2 (halakhah ח in
the text). Two gardens lie at different levels. Rabbi Meir and Rabbi
Yehuda give the intervening crop to different owners. Rabbi Shimon
uses the upper owner's reach. Ephraim reports division in the name of
Reish Lakish. Rabbi Yohanan reports the qualification about straining
in Rabbi Yannai's name. We take reach as an input, leaving aside the
ten-handbreadth teaching whose point of reference is disputed.

MODELING: The crop has divisible nonnegative value. We interpret
division as equal shares and use twice each award to avoid rounding.
Reachable and remaining values exhaust the crop. No conclusion concerns
ownership of the underlying soil. The unqualified Rabbi Shimon is indexed
as Rabbi Shimon bar Yochai by convention.

SOURCE: Venice Jerusalem Talmud Bava Batra 1:5:1–2 (halakhah ז).
Without mutual consent each share must reach the specified size.
Rabbi Yehuda gives nine half-kav measures per field share, Rabbi Akiva
a quarter-kav measure per garden share. The anonymous minima are nine kav
for each field share and half a kav for each garden share.

MODELING: Land is measured by sowing capacity in quarter-kav units.
We test proposed shares separately from the existence of a possible
cut. For the latter only, any integer cut is available. Title, shape,
paths, buildings and other obstacles are excluded. The courtyard model
uses a separate linear cubit count with one doorway per owner. Doorway
clearance is not an award of title.
-/

namespace Talmud.Property

inductive Crop
  | upper | lower | reach | equal
  deriving DecidableEq

def Crop.speaker : Crop → Person
  | .upper => Catalog.«rabbi-meir»
  | .lower => Catalog.«rabbi-yehudah-b-ilai»
  | .reach => Catalog.«shimon-bar-yochai»
  | .equal => Catalog.«rabbi-shimon-b-lakish»

def award (v : Crop) (near far : Nat) : Nat × Nat :=
  match v with
  | .upper => (2 * (near + far), 0)
  | .lower => (0, 2 * (near + far))
  | .reach => (2 * near, 2 * far)
  | .equal => (near + far, near + far)

theorem conservation (v : Crop) (near far : Nat) :
    (award v near far).1 + (award v near far).2 = 2 * (near + far) := by
  cases v <;> simp [award] <;> omega

/-- Averaging the two all-or-nothing rulings gives the equal split.
This is an arithmetic comparison, not a reported argument. -/
theorem midpoint (m y : Crop) (hm : m.speaker = Catalog.«rabbi-meir»)
    (hy : y.speaker = Catalog.«rabbi-yehudah-b-ilai») (near far : Nat) :
    (award m near far).1 + (award y near far).1 = 2 * (award .equal near far).1 ∧
    (award m near far).2 + (award y near far).2 = 2 * (award .equal near far).2 := by
  cases m <;> cases y <;> simp [Crop.speaker, Catalog.«shimon-bar-yochai», Catalog.«rabbi-meir»,
    Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-shimon-b-lakish»] at hm hy
  simp [award]

theorem reach_matches_whole (v : Crop) (hv : v.speaker = Catalog.«shimon-bar-yochai»)
    (near far : Nat) :
    (award v near far = award .upper near far ↔ far = 0) ∧
    (award v near far = award .lower near far ↔ near = 0) := by
  cases v <;> simp [Crop.speaker, Catalog.«shimon-bar-yochai», Catalog.«rabbi-meir»,
    Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-shimon-b-lakish»] at hv
  simp [award]
  omega

theorem reach_matches_split (v w : Crop) (hv : v.speaker = Catalog.«shimon-bar-yochai»)
    (hw : w.speaker = Catalog.«rabbi-shimon-b-lakish») (near far : Nat) :
    award v near far = award w near far ↔ near = far := by
  cases v <;> cases w <;> simp [Crop.speaker, Catalog.«shimon-bar-yochai», Catalog.«rabbi-meir»,
    Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-shimon-b-lakish»] at hv hw
  simp [award]
  omega

theorem all_distinct (near far : Nat) :
    (∀ v w : Crop, award v near far = award w near far → v = w) ↔
      0 < near ∧ 0 < far ∧ near ≠ far := by
  constructor
  · intro h
    have hu := h .reach .upper
    have hl := h .reach .lower
    have he := h .reach .equal
    simp [award] at hu hl he
    omega
  · intro h v w
    cases v <;> cases w <;> simp [award] <;> omega

/-- A change in reach moves value between classes but preserves the total. -/
theorem detects_reach (v : Crop) (near far extra : Nat) (pos : 0 < extra) :
    award v (near + extra) far ≠ award v near (far + extra) ↔
      v.speaker = Catalog.«shimon-bar-yochai» := by
  cases v <;> simp [award, Crop.speaker, Catalog.«shimon-bar-yochai», Catalog.«rabbi-meir»,
    Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-shimon-b-lakish»] <;> omega

inductive Plot
  | field | garden
  deriving DecidableEq

def Plot.speaker : Plot → Person
  | .field => Catalog.«rabbi-yehudah-b-ilai»
  | .garden => Catalog.«rabbi-akiva»

def minimum (p : Plot) (named : Bool) : Nat :=
  match p, named with
  | .field, false => 36
  | .field, true => 18
  | .garden, false => 2
  | .garden, true => 1

def enough (p : Plot) (named consent : Bool) (l r : Nat) : Prop :=
  consent = true ∨ (minimum p named ≤ l ∧ minimum p named ≤ r)

def possible (p : Plot) (named : Bool) (total : Nat) : Prop :=
  ∃ l r, l + r = total ∧ enough p named false l r

theorem possible_iff (p : Plot) (named : Bool) (total : Nat) :
    possible p named total ↔ 2 * minimum p named ≤ total := by
  constructor
  · rintro ⟨l, r, h, he⟩
    simp [enough] at he
    omega
  · intro h
    refine ⟨minimum p named, total - minimum p named, by omega, ?_⟩
    simp [enough]
    omega

theorem field_gap (p : Plot) (hp : p.speaker = Catalog.«rabbi-yehudah-b-ilai»)
    (total : Nat) :
    (possible p true total ∧ ¬ possible p false total) ↔ 36 ≤ total ∧ total < 72 := by
  cases p <;> simp [Plot.speaker, Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-akiva»] at hp
  simp [possible_iff, minimum]

theorem garden_gap (p : Plot) (hp : p.speaker = Catalog.«rabbi-akiva»)
    (total : Nat) :
    (possible p true total ∧ ¬ possible p false total) ↔ total = 2 ∨ total = 3 := by
  cases p <;> simp [Plot.speaker, Catalog.«rabbi-yehudah-b-ilai», Catalog.«rabbi-akiva»] at hp
  simp [possible_iff, minimum]
  omega

theorem compulsory_gap (p : Plot) (consent : Bool) (l r : Nat) :
    (enough p true consent l r ∧ ¬ enough p false consent l r) ↔
      consent = false ∧ minimum p true ≤ min l r ∧ min l r < minimum p false := by
  cases consent <;> simp [enough] <;> omega

theorem unique_cut (p : Plot) (named : Bool) (l r : Nat)
    (tight : l + r = 2 * minimum p named) :
    enough p named false l r ↔ l = minimum p named ∧ r = minimum p named := by
  simp [enough]
  omega

def courtyard (p : Person) (side : Nat) : Prop :=
  (p = Catalog.«rabbi-yochanan-b-napacha» ∧ 4 ≤ side - 4) ∨
  (p = Catalog.«bar-kappara» ∧ 8 ≤ side)

theorem doorway_equivalence (side : Nat) :
    courtyard Catalog.«rabbi-yochanan-b-napacha» side ↔
    courtyard Catalog.«bar-kappara» side := by
  simp [courtyard, Catalog.«rabbi-yochanan-b-napacha», Catalog.«bar-kappara»]
  omega

theorem clearance_gap (l r : Nat) :
    ((4 ≤ l ∧ 4 ≤ r) ∧ ¬ (courtyard Catalog.«rabbi-yochanan-b-napacha» l ∧
      courtyard Catalog.«rabbi-yochanan-b-napacha» r)) ↔
      4 ≤ min l r ∧ min l r < 8 := by
  simp [courtyard, Catalog.«rabbi-yochanan-b-napacha», Catalog.«bar-kappara»]
  omega

end Talmud.Property
