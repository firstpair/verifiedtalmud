import VerifiedTalmud.Catalog

namespace Talmud.SabbathWriting
open Catalog
set_option autoImplicit false

/-! SOURCE: Bavli Shabbat 103a:9–10. The explanations concern one
writer doing the same two-letter act with either hand. Assume legible
marks throughout. Each hand is tested separately. -/
inductive Hand where
  | left | right
  deriving DecidableEq

inductive Writer where
  | left | right | both
  deriving DecidableEq

def ordinary (w : Writer) (h : Hand) : Prop :=
  w = .both ∨ (w = .left ∧ h = .left) ∨ (w = .right ∧ h = .right)

def reading (p : Person) (w : Writer) : Prop :=
  (p = «rabbi-yirmeyah» ∧ w = .left) ∨ (p = «abaye» ∧ w = .both)

theorem both_hands (w : Writer) :
    (∀ h, ordinary w h) ↔ reading «abaye» w := by
  simp [reading, «abaye», «rabbi-yirmeyah»]
  constructor
  · intro h
    have l := h .left
    have r := h .right
    cases w <;> simp [ordinary] at l r ⊢
  · intro hw h
    exact Or.inl hw

theorem left_only (w : Writer) (h : reading «rabbi-yirmeyah» w) :
    ordinary w .left ∧ ¬ ordinary w .right ∧ ¬ reading «abaye» w := by
  simp [reading, «abaye», «rabbi-yirmeyah»] at h ⊢
  simp [h, ordinary]

/-- An alternative explanation of the first clause by the marking
criterion. The marks are stipulated to work as marks with either hand. -/
def explains (teacher view : Person) : Prop :=
  teacher = «rav-yaakov-son-of-yaakovs-daughter» ∧ view = «rabbi-yose-b-chalafta»

def covered (teacher view : Person) (w : Writer) (h : Hand) : Prop :=
  ordinary w h ∨ explains teacher view

theorem marking_difference (w : Writer) :
    (∃ h, covered «rav-yaakov-son-of-yaakovs-daughter» «rabbi-yose-b-chalafta» w h ∧
      ¬ ordinary w h) ↔ ¬ reading «abaye» w := by
  rw [← both_hands]
  simp [covered, explains]

/-! DISPUTE: Jerusalem Shabbat 12:3:5. Compare the two explicit
contrasting cases without extrapolating to every possible pair. -/
inductive Pair where
  | repeatedWord | differentNonword

def counts (p : Option Person) (c : Pair) : Prop :=
  match c with
  | .repeatedWord => p = some «rabbi-yehudah-b-ilai»
  | .differentNonword => p = none

theorem neither_stricter :
    ¬ (∀ c, counts (some «rabbi-yehudah-b-ilai») c → counts none c) ∧
    ¬ (∀ c, counts none c → counts (some «rabbi-yehudah-b-ilai») c) := by
  constructor
  · intro h
    exact nomatch h .repeatedWord rfl
  · intro h
    exact nomatch h .differentNonword rfl

/-! SOURCE: Jerusalem 12:4:2 and Bavli 104b:9.
MODELING: The Jerusalem report supplies a positive instance only. Its
last word בסררה is left uninterpreted. The distinction between moving
sheets and altering their support belongs to the Bavli's answer. -/
def jerusalemCase (reporter source : Person) (ink support : Prop) : Prop :=
  reporter = «rabbi-yaakov-b-acha» ∧ source = «rabbi-elazar-b-pedat» ∧ ink ∧ support

def portable (p : Person) (together needsAlteration : Prop) : Prop :=
  p = «rabbi-ammi» ∧ (together ∨ ¬ needsAlteration)

theorem durability_independent :
    ¬ (∀ a b : Prop, a ∨ b →
       jerusalemCase «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» a b) ∧
    (∀ a b : Prop, jerusalemCase «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» a b →
      a ∧ b) := by
  exact ⟨fun h => (h True False (.inl trivial)).2.2.2, fun _ _ h => h.2.2⟩

theorem distance_insufficient :
    ¬ ∃ rule : Prop → Prop, ∀ together alteration : Prop,
      portable «rabbi-ammi» together alteration ↔ rule together := by
  rintro ⟨rule, h⟩
  have accepted := (h False False).mp ⟨rfl, Or.inr id⟩
  have denied := (h False True).mpr accepted
  exact denied.2.elim id (fun n => n trivial)

/-! SOURCE: Bavli 105a:6–7, Jerusalem 12:6:1–2.
MODELING: one threshold inquiry, no attempt to count offerings. The
two counts refer to lapses separated by awareness on the same Sabbath. -/
def reaches (p : Option Person) (a b : Nat) : Prop :=
  2 ≤ a ∨ 2 ≤ b ∨ (p = some «rabban-gamliel» ∧ 2 ≤ a + b)

theorem exact_split (a b : Nat) :
    (reaches (some «rabban-gamliel») a b ∧ ¬ reaches none a b) ↔ a = 1 ∧ b = 1 := by
  simp [reaches]
  omega

def combined (reporter source : Person) (a b : Nat) : Prop :=
  reporter = «rabbi-abun-jerusalem» ∧ source = «rabbi-yochanan-b-napacha» ∧
  2 ≤ a + b

theorem joined_total (a b : Nat) :
    reaches (some «rabban-gamliel») a b ↔
    combined «rabbi-abun-jerusalem» «rabbi-yochanan-b-napacha» a b := by
  simp [reaches, combined]
  omega

end Talmud.SabbathWriting
