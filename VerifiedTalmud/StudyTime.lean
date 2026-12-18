import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 30a:1–6,9–10. Rava's advice to Rabbi Natan bar Ami
has two reported windows. The comparison with Rabbi Yehuda and Rabbi
Nehemiah does not say which of them took which side.
MODELING: Compare ages only, without conflating the subjects of the
advice and the verse. Use whole years, lower bound included. Test
both conventions for "until". Compare a grandfather's actual teaching
to the narrower obligation in the Gemara's resolution, then consider
the anonymous daily application of a teaching reported by Rav Safra.
Use equal indivisible study slots only for testing exact thirds.
-/

namespace Talmud.StudyTime
open Catalog

def window (late closed : Bool) (age : Nat) :=
  let start : Nat := if late then 18 else 16
  start ≤ age ∧ age < start + 6 + (if closed then 1 else 0)

def advice (speaker hearer : Person) (late closed : Bool) (age : Nat) :=
  speaker = «rava» ∧ hearer = «rabbi-natan-bar-ami» ∧ window late closed age

def attribution1 : List String := ["הוה", "אמינא", "לשטן", "גירא", "בעיניך", "א\"ל", "רבא", "לר'", "נתן", "בר", "אמי", "אדידך", "על", "צוארי", "דבריך", "משיתסר", "ועד", "עשרים", "ותרתי", "ואמרי", "לה", "מתמני", "סרי", "עד", "עשרים", "וארבעה"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution1.drop 0).take 2 = ["הוה", "אמינא"]) else
  if p = «satan» then decide ((attribution1.drop 2).take 1 = ["לשטן"]) else
  false

theorem secure_ages (age : Nat) :
    (participant «rav-chisda» = true ∧
     participant «satan» = true) ∧
    (¬ ∃ late closed, advice «rava» «rabbi-natan-bar-ami» late closed 14) ∧
        ((∀ late closed, advice «rava» «rabbi-natan-bar-ami» late closed age) ↔
      18 ≤ age ∧ age < 22) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by simp [advice, window, Bool.exists_bool], ?_⟩
  simp [advice, window, Bool.forall_bool]
  omega

theorem possible_ages (age : Nat) :
    (∃ late closed, advice «rava» «rabbi-natan-bar-ami» late closed age) ↔
      16 ≤ age ∧ age ≤ 24 := by
  simp [advice, window, Bool.exists_bool]
  omega

theorem sensitive_endpoints (age : Nat) :
    (∃ late, advice «rava» «rabbi-natan-bar-ami» late true age ∧
      ¬ advice «rava» «rabbi-natan-bar-ami» late false age) ↔
    age = 22 ∨ age = 24 := by
  simp [advice, window, Bool.exists_bool]
  omega

/-- The flag records a possible allocation of positions, never an attribution. -/
def tanna (teacher : Person) (yehudaLate closed : Bool) (age : Nat) :=
  (teacher = «rabbi-yehudah-b-ilai» ∧ window yehudaLate closed age) ∨
  (teacher = «rabbi-nehemiyah» ∧ window (!yehudaLate) closed age)

theorem shared_window (assignment closed : Bool) (age : Nat) :
    (tanna «rabbi-yehudah-b-ilai» assignment closed age ∧
     tanna «rabbi-nehemiyah» assignment closed age) ↔
    (∀ late, advice «rava» «rabbi-natan-bar-ami» late closed age) := by
  cases assignment <;> simp [tanna, advice, Bool.forall_bool,
    «rabbi-yehudah-b-ilai», «rabbi-nehemiyah», and_comm]

theorem disagreement_bands (assignment : Bool) (age : Nat) :
    (¬ (tanna «rabbi-yehudah-b-ilai» assignment true age ↔
        tanna «rabbi-nehemiyah» assignment true age)) ↔
     (16 ≤ age ∧ age < 18) ∨ (22 < age ∧ age ≤ 24) := by
  cases assignment <;> simp [tanna, window,
    «rabbi-yehudah-b-ilai», «rabbi-nehemiyah»] <;> omega

inductive Subject where
  | torah | mishnah | talmud | halakhot | aggadot
  deriving DecidableEq

/-- Profile of a paternal grandfather's instruction, restricted to five subjects.
Use Rava's Torah gloss for the minimum. No claim about the rest of Scripture. -/
def completeExample (student : Person) (studied : Subject → Prop) :=
  student = «zevulun-ben-dan» ∧ ∀ s, studied s

def meetsMinimum (reporter teacher gloss : Person) (studied : Subject → Prop) :=
  reporter = «rav-yehudah-b-yechezkel» ∧ teacher = «shmuel-(amora)» ∧
  gloss = «rava» ∧ studied .torah

theorem sufficient (studied : Subject → Prop)
    (h : completeExample «zevulun-ben-dan» studied) :
    meetsMinimum «rav-yehudah-b-yechezkel» «shmuel-(amora)» «rava» studied := by
  exact ⟨rfl, rfl, rfl, h.2 .torah⟩

theorem exact_gap (studied : Subject → Prop) :
    (meetsMinimum «rav-yehudah-b-yechezkel» «shmuel-(amora)» «rava» studied ∧
     ¬ completeExample «zevulun-ben-dan» studied) ↔
    studied .torah ∧ ∃ s, s ≠ .torah ∧ ¬ studied s := by
  simp [meetsMinimum, completeExample]
  grind

theorem no_extra_subject_forced (s : Subject) :
    (∀ studied, meetsMinimum «rav-yehudah-b-yechezkel» «shmuel-(amora)» «rava» studied →
        studied s) ↔ s = .torah := by
  constructor
  · intro h
    exact h (fun t => t = .torah) ⟨rfl, rfl, rfl, rfl⟩
  · rintro rfl _ h
    exact h.2.2.2

/-- The order of the three entries is Scripture, Mishnah, Talmud. -/
def thirds (reporter teacher : Person) (x y z : Nat) :=
  reporter = «rav-safra» ∧ teacher = «rabbi-yehoshua-b-hananyah» ∧ x = y ∧ y = z

theorem divisible_slots (budget : Nat) :
    (∃ x y z, thirds «rav-safra» «rabbi-yehoshua-b-hananyah» x y z ∧
      x+y+z=budget) ↔ budget % 3 = 0 := by
  simp only [thirds, eq_self, true_and]
  constructor
  · rintro ⟨x,y,z,h⟩
    omega
  · intro h
    exact ⟨budget/3,budget/3,budget/3,by omega⟩

theorem successive_horizons (x y z a b c : Nat)
    (h : thirds «rav-safra» «rabbi-yehoshua-b-hananyah» x y z) :
    thirds «rav-safra» «rabbi-yehoshua-b-hananyah» (x+a) (y+b) (z+c) ↔
      thirds «rav-safra» «rabbi-yehoshua-b-hananyah» a b c := by
  simp [thirds] at h ⊢
  omega

theorem final_balance_insufficient (n : Nat) (hn : n > 0) :
    thirds «rav-safra» «rabbi-yehoshua-b-hananyah» (n+0) (0+n) (0+n) ∧
    ¬ thirds «rav-safra» «rabbi-yehoshua-b-hananyah» n 0 0 ∧
    ¬ thirds «rav-safra» «rabbi-yehoshua-b-hananyah» 0 n n := by
  simp [thirds]
  omega

end Talmud.StudyTime
