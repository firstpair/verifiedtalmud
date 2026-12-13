import VerifiedTalmud.Catalog

namespace Talmud.MealBlessings
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Berakhot 7:5 and 8:5.
Keep an unsettled extension separate from the case of one house. -/

def disputedExtension (a b source : Person) (twoHouses allow : Prop) : Prop :=
  a = «rabbi-yonah» ∧ b = «rebbi-abba-b-zamina» ∧ source = «rav-zera» ∧
    (twoHouses → allow)

def join (authority : Person) (eligible visible planned : Prop) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧ eligible ∧ visible ∧ planned

/-- Hold the other two conditions fixed and toggle only the
unresolved extension to two houses. -/
theorem extension_matters (two visible planned : Prop) :
    let eligible := disputedExtension «rabbi-yonah» «rebbi-abba-b-zamina» «rav-zera» two
    (join «rabbi-yochanan-b-napacha» (eligible True) visible planned ∧
    ¬ join «rabbi-yochanan-b-napacha» (eligible False) visible planned) ↔
    two ∧ visible ∧ planned := by
  simp [join,disputedExtension]
  grind

theorem visibility_insufficient :
    ¬ ∃ classify : Prop → Prop, ∀ v p,
      join «rabbi-yochanan-b-napacha» True v p ↔ classify v := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [join] at a b
  exact b a

/-- 7:5:8. Only the two stated objections to using the cup.
Take an initially undamaged cup with no subsequent repair. -/
def passesCup (p : Person) (required volume tasted : Nat) : Prop :=
  p = «rabbi-elazar-b-pedat» ∧ required ≤ volume - tasted ∧ tasted = 0

theorem adequate_but_tasted (m n t : Nat) (enough : m + t ≤ n) :
    ¬ passesCup «rabbi-elazar-b-pedat» m n t ↔ 0 < t := by
  simp [passesCup]
  omega

theorem equal_remainders (m : Nat) :
    ¬ ∃ f : Nat → Prop, ∀ n t, t ≤ n →
      (passesCup «rabbi-elazar-b-pedat» m n t ↔ f (n-t)) := by
  rintro ⟨f,h⟩
  have a := h m 0 (Nat.zero_le _)
  have b := h (m+1) 1 (by omega)
  simp [passesCup] at a b
  exact b a

/-! 7:5:9. Only the two within-category priorities are given. -/
inductive Occasion where
  | dayHonor | nightHonor | dayKiddush | nightKiddush

def respects (p : Person) (rank : Occasion → Nat) : Prop :=
  p = «rebbi-tanhum-b-yudan» ∧
  rank .dayHonor < rank .nightHonor ∧ rank .nightKiddush < rank .dayKiddush

theorem time_does_not_rank (rank : Occasion → Nat) (h : respects «rebbi-tanhum-b-yudan» rank) :
    rank .dayHonor ≠ rank .dayKiddush ∨ rank .nightHonor ≠ rank .nightKiddush := by
  unfold respects at h
  omega

theorem cross_priority_undetermined :
    (∃ r, respects «rebbi-tanhum-b-yudan» r ∧ r .dayHonor < r .nightKiddush) ∧
    (∃ r, respects «rebbi-tanhum-b-yudan» r ∧ r .nightKiddush < r .dayHonor) := by
  exact ⟨⟨fun | .dayHonor => 0 | .nightHonor => 1 | .nightKiddush => 2 | .dayKiddush => 3,
    by unfold respects; decide⟩,
    ⟨fun | .dayHonor => 2 | .nightHonor => 3 | .nightKiddush => 0 | .dayKiddush => 1,
    by unfold respects; decide⟩⟩

/-- 7:5:11. Follow the four stated recommendations, treating
wrapping oneself as a distinct action. -/
inductive State where
  | walking | standing | sitting | reclining | wrapped

def grace (p : Person) (s : State) : Option State :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then
    match s with
    | .walking => some .standing
    | .standing => some .sitting
    | .sitting => some .reclining
    | .reclining => some .wrapped
    | .wrapped => none
  else none

theorem meal_inferred (a b c : State)
    (one : grace «rabbi-abba-b-r-hiyya-b-abba» a = some c)
    (two : grace «rabbi-abba-b-r-hiyya-b-abba» b = some c) : a = b := by
  cases a <;> cases b <;> simp_all [grace] <;> grind

/-! DISPUTE: 8:5:1–2. The Mishnah and Rabbi Yehuda give two
orders for each House. Represent the four positions by ranks 1–4.
The table is exhaustive only for these two accounts. -/
inductive House where
  | shammai | hillel
  deriving DecidableEq

inductive Rite where
  | grace | spices | lamp | distinction
  deriving DecidableEq

def rank (p : Option Person) (h : House) (r : Rite) : Nat :=
  match p, h, r with
  | _, _, .distinction => 4
  | none, _, .lamp => 1
  | none, .shammai, .grace | none, .hillel, .spices => 2
  | none, _, _ => 3
  | some _, _, .grace => 1
  | some _, .shammai, .spices | some _, .hillel, .lamp => 2
  | some _, _, _ => 3

theorem shifted_dispute (r : Rite) :
    (rank none .shammai r ≠ rank none .hillel r ↔ r = .grace ∨ r = .spices) ∧
    (rank (some «rabbi-yehudah-b-ilai») .shammai r ≠
     rank (some «rabbi-yehudah-b-ilai») .hillel r ↔ r = .lamp ∨ r = .spices) := by
  cases r <;> decide

theorem fixed_position (r : Rite) :
    (∀ h k, rank none h r = rank (some «rabbi-yehudah-b-ilai») k r) ↔
    r = .distinction := by
  constructor
  · intro h
    have a := h .shammai .shammai
    have b := h .hillel .hillel
    cases r <;> simp [rank] at *
  · rintro rfl h k
    exact rfl

def practice (reporter source : Person) (p : Option Person) (h : House) : Prop :=
  (reporter = «rabbi-abba» ∨ reporter = «rav-yehudah-b-yechezkel») ∧
    source = «rav» ∧ rank p h .spices < rank p h .lamp

theorem order_identifies (p : Option Person) (h : House)
    (accounts : p = none ∨ p = some «rabbi-yehudah-b-ilai») :
    (practice «rabbi-abba» «rav» p h ∧ practice «rav-yehudah-b-yechezkel» «rav» p h) ↔
    p = some «rabbi-yehudah-b-ilai» ∧ h = .shammai := by
  rcases accounts with rfl | rfl <;> cases h <;> simp [practice,rank]

end Talmud.MealBlessings
