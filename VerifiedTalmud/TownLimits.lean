import VerifiedTalmud.Catalog

namespace Talmud.TownLimits
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Eruvin 4:5–6. Take one line of travel.
The four cubits are a single choice of direction in Rabbi Yehuda's
Mishnah clause, distinct from the later case of an awake person. -/

inductive Direction where
  | east | west

def chosen (p : Person) (dir : Direction) (east west : Nat) : Prop :=
  p = «rabbi-yehudah-b-ilai» ∧
    match dir with
    | .east => east ≤ 4 ∧ west = 0
    | .west => west ≤ 4 ∧ east = 0

def wide (p : Person) (east west : Nat) : Prop :=
  p = «rabbi-yohanan-b-nuri» ∧ east ≤ 2000 ∧ west ≤ 2000

theorem one_choice (e w : Nat) :
    (∃ d, chosen «rabbi-yehudah-b-ilai» d e w) ↔
    e+w ≤ 4 ∧ (e = 0 ∨ w = 0) := by
  constructor
  · rintro ⟨d,h⟩
    cases d <;> simp [chosen] at h <;> omega
  · rintro ⟨h,a|b⟩
    · exact ⟨.west,rfl,by simp [a]; omega⟩
    · exact ⟨.east,rfl,by simp [b]; omega⟩

theorem exact_difference (e w : Nat) :
    (wide «rabbi-yohanan-b-nuri» e w ∧ ¬ ∃ d, chosen «rabbi-yehudah-b-ilai» d e w) ↔
    (max e w ≤ 2000 ∧ (4 < max e w ∨ (0 < e ∧ 0 < w))) := by
  rw [one_choice]
  simp [wide]
  omega

/-- Two four-cubit intervals with positive common length.
The middle traveler is between the two others on the line. -/
def overlap (gap : Nat) : Prop := gap < 4

def likeCourtyards (p : Person) (x y : Nat) : Prop :=
  p = «shimon-bar-yochai» ∧ overlap x ∧ overlap y ∧ ¬ overlap (x+y)

theorem possible_middle (total : Nat) :
    (∃ x y, x+y = total ∧ likeCourtyards «shimon-bar-yochai» x y) ↔
    4 ≤ total ∧ total ≤ 6 := by
  simp [likeCourtyards, overlap]
  constructor
  · rintro ⟨x,y,eq,h⟩
    omega
  · intro h
    exact ⟨3,total-3,by omega⟩

theorem no_common_point (x y : Nat) (h : likeCourtyards «shimon-bar-yochai» x y) :
    ¬ ∃ z : Nat, z < 4 ∧ x ≤ z ∧ z < x+4 ∧ x+y ≤ z ∧ z < x+y+4 := by
  have gap := h.2.2.2
  unfold overlap at gap
  rintro ⟨z,h₁,_,_,h₂,_⟩
  omega

/-! SOURCE: 5:2:1–3. Measure in thirds of a cubit.
Use the 141⅓ and 2,000 cubit limits as two numerical tests.
All independent geometric eligibility requirements are assumed. -/

def within (reporter : Person) (outerGap offset : Nat) : Prop :=
  reporter = «rabbi-yaakov-b-acha» ∧ outerGap ≤ 424 ∧ offset ≤ 6000

theorem equal_buffers (g : Nat) :
    within «rabbi-yaakov-b-acha» g 0 ↔
    ∃ a b : Nat, a+b = g ∧ a ≤ 212 ∧ b ≤ 212 := by
  simp [within]
  constructor
  · intro h
    exact ⟨min g 212,g-212,by omega⟩
  · rintro ⟨a,b,eq,h⟩
    omega

theorem neither_bound_replaces_other :
    (∃ g d : Nat, g ≤ 424 ∧ ¬ within «rabbi-yaakov-b-acha» g d) ∧
    (∃ g d : Nat, d ≤ 6000 ∧ ¬ within «rabbi-yaakov-b-acha» g d) := by
  exact ⟨⟨424,6001,by simp [within]⟩,⟨425,6000,by simp [within]⟩⟩

/-- Identify only the two measuring viewpoints mentioned in 5:2:3.
No assertion about the actual coordinates of the tripod. -/
inductive Layout where
  | row | tripod
  deriving DecidableEq

def reading (p : Person) (l : Layout) : Prop :=
  (p = «shmuel-(amora)» ∧ l = .row) ∨ (p = «bar-kappara» ∧ l = .tripod)

def middle (p : Person) (l : Layout) (fromSecond : Bool) : Nat :=
  if p = «rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ l = .tripod then
    if fromSecond then 1 else 2
  else 0

theorem viewpoint (p : Person) (l : Layout) (h : reading p l) :
    (p = «shmuel-(amora)» ↔ ∀ a b,
      middle «rebbi-samuel-the-brother-of-rebbi-berekhiah» l a =
      middle «rebbi-samuel-the-brother-of-rebbi-berekhiah» l b) ∧
    (p = «bar-kappara» ↔ ∃ a b,
      middle «rebbi-samuel-the-brother-of-rebbi-berekhiah» l a ≠
      middle «rebbi-samuel-the-brother-of-rebbi-berekhiah» l b) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [middle,«shmuel-(amora)»,«bar-kappara»]
  · constructor
    · constructor
      · intro eq
        exact absurd eq (by decide)
      · intro all
        exact absurd (all false true) (by decide)
    · exact ⟨fun _ => ⟨false,true,by decide⟩, fun _ => rfl⟩

/-! SOURCE: 5:3:1–4. Limit this test to a mountain where the
ordinary way around is unavailable. Treat the lower surveyor's
rope position as a separate condition from the length of rope. -/
inductive Lower where
  | foot | waist | heart
  deriving DecidableEq

def method (teacher : Option Person) (lower : Lower) : Prop :=
  lower ≠ .heart ∨ teacher = some «rabbi-meir»

def rope (reporter source : Person) (length : Nat) : Prop :=
  reporter = «rav-zera» ∧ source = «mar-ukva» ∧ length = 50

theorem exact_survey_dispute (pos : Lower) (n : Nat) :
    ((method (some «rabbi-meir») pos ∧ rope «rav-zera» «mar-ukva» n) ∧
     ¬ (method none pos ∧ rope «rav-zera» «mar-ukva» n)) ↔
    pos = .heart ∧ n = 50 := by
  cases pos <;> simp [method,rope]

theorem rope_count_not_enough :
    ¬ ∃ f : Nat → Prop, ∀ l n,
      (rope «rav-zera» «mar-ukva» l ∧ n = 40 ↔ f (l*n)) := by
  rintro ⟨f,h⟩
  have a := h 50 40
  have b := h 4 500
  simp [rope] at a b
  exact b a

/-- SOURCE: 4:10:1–2. Model the argument from the final clause
'three he may not enter' alongside Rabbi Shimon's wider allowance.
The interlocutor named Yose is left without a patronymic. -/
def withinFifteen (p : Person) (units distance : Nat) : Prop :=
  p = «shimon-bar-yochai» ∧ 0 < distance ∧ distance ≤ 15*units

theorem reentry_gap (u d : Nat) (scale : 0 < u) :
    (withinFifteen «shimon-bar-yochai» u d ∧ ¬ (0 < d ∧ d < 3*u)) ↔
    3*u ≤ d ∧ d ≤ 15*u := by
  simp [withinFifteen]
  omega

theorem between_two_and_three (u : Nat) (scale : 0 < u) :
    (∃ d, withinFifteen «shimon-bar-yochai» u d ∧ 2*u < d ∧ d < 3*u) ↔
    1 < u := by
  simp [withinFifteen]
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨2*u+1,by omega⟩

end Talmud.TownLimits
