import VerifiedTalmud.Catalog

namespace Talmud.Removal
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Sheviit 9:3–6. A deadline is
the first day the corresponding kind is absent from the field.
Ignore regional exceptions and assume no reappearance. -/

def field (p : Person) (openCrop guarded : Prop) : Prop :=
  openCrop ∨ (p = «rabbi-yose-b-chalafta» ∧ guarded)

theorem guarded_only (o g : Prop) :
    (field «rabbi-yose-b-chalafta» o g ∧ ¬ field «shimon-bar-yochai» o g) ↔
    ¬ o ∧ g := by
  simp [field,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»]
  grind

/-! 9:4:1–2. Order the three kinds by disappearance, with ties
allowed. Track permission for a selected kind with deadline d. -/
def still (p : Person) (first last d day : Nat) : Prop :=
  if p = «rabbi-eliezer-b-hyrcanus» then day < first
  else if p = «rabbi-yehoshua-b-hananyah» then day < last
  else day < d

theorem sandwich (a b d t : Nat) (lo : a ≤ d) (hi : d ≤ b) :
    (still «rabbi-eliezer-b-hyrcanus» a b d t → still «rabban-gamliel» a b d t) ∧
    (still «rabban-gamliel» a b d t → still «rabbi-yehoshua-b-hananyah» a b d t) := by
  simp [still,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»]
  omega

theorem mixed_barrel (a b t : Nat) :
    (¬ still «rabbi-eliezer-b-hyrcanus» a b a t ∧
     still «rabbi-yehoshua-b-hananyah» a b a t) ↔
    ¬ still «rabban-gamliel» a b a t ∧ still «rabban-gamliel» a b b t := by
  simp [still,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»]

theorem exact_consensus (a b : Nat) (ordered : a ≤ b) :
    (∀ d t, a ≤ d → d ≤ b →
      (still «rabbi-eliezer-b-hyrcanus» a b d t ↔ still «rabban-gamliel» a b d t) ∧
      (still «rabban-gamliel» a b d t ↔ still «rabbi-yehoshua-b-hananyah» a b d t)) ↔
      a = b := by
  simp [still,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabban-gamliel»]
  constructor
  · intro h
    have witness := h a a (Nat.le_refl _) ordered
    omega
  · intro h d t lo hi
    omega

theorem intermediate_kind (a d b : Nat) (early : a < d) (late : d < b) :
    (∃ t, still «rabban-gamliel» a b d t ∧ ¬ still «rabbi-eliezer-b-hyrcanus» a b d t) ∧
    (∃ t, still «rabbi-yehoshua-b-hananyah» a b d t ∧ ¬ still «rabban-gamliel» a b d t) := by
  exact ⟨⟨a,early,Nat.lt_irrefl _⟩,⟨d,late,Nat.lt_irrefl _⟩⟩

/-! 9:5:5. Separate the actual rainfall from its normal date.
Seven unbroken days suffice and are not assumed necessary. -/
def reached (p : Person) (dependent : Bool) (actual expected : Prop) : Prop :=
  p = «rabbi-yose-b-chalafta» ∧ if dependent then actual else expected

def rain (p : Person) (days : Nat) (actual : Prop) : Prop :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ (7 ≤ days → actual)

theorem calendar_divergence (a e : Prop) :
    (reached «rabbi-yose-b-chalafta» true a e ↔
      reached «rabbi-yose-b-chalafta» false a e) ↔ (a ↔ e) := by
  simp [reached]

theorem guaranteed_second (n : Nat) :
    (∀ a e : Prop, rain «rabban-shimon-b-gamliel-(ii)» n a →
      reached «rabbi-yose-b-chalafta» true a e) ↔ 7 ≤ n := by
  constructor
  · intro h
    exact (h (7 ≤ n) False ⟨rfl,id⟩).2
  · intro hn a e h
    exact ⟨rfl,h.2 hn⟩

/-! 9:5:8. Track the scope of the reported answer separately from
whether the later analogy about buying bran is persuasive. -/
def answer (asker responder : Person) (permitted : Prop) : Prop :=
  asker = «rebbi-levi-from-sennabaris» ∧ responder = «rebbi-abba-b-zavida» ∧ permitted

def opposition (speaker : Person) (permitted : Prop) : Prop :=
  speaker = «rebbi-shammai» ∧ ¬ permitted

theorem no_common_answer :
    ¬ ∃ v, answer «rebbi-levi-from-sennabaris» «rebbi-abba-b-zavida» v ∧
      opposition «rebbi-shammai» v := by
  rintro ⟨v,a,b⟩
  exact b.2 a.2.2

inductive Knowledge where
  | suspected | unknown | clear
  deriving DecidableEq

def purchase (p : Option Person) (k : Knowledge) : Prop :=
  k ≠ .suspected ∨ p = some «rabbi-yirmeyah»

theorem narrow_dispute (k : Knowledge) :
    (purchase (some «rabbi-yirmeyah») k ∧ ¬ purchase none k) ↔ k = .suspected := by
  cases k <;> simp [purchase]

/-! 9:6:1–2. Rabbi Shimon explicitly mentions storage. Do not infer
a prohibition elsewhere by silence. -/
def after (authority : Person) (rich stored otherCase : Prop) : Prop :=
  if authority = «rabbi-yehudah-b-ilai» then ¬ rich
  else if authority = «rabbi-yose-b-chalafta» then True
  else ¬ rich ∨ stored ∨ otherCase

theorem stored_exception (rich : Prop) :
    (∀ other, (after «shimon-bar-yochai» rich True other ↔
        after «rabbi-yose-b-chalafta» rich True other) ∧
      (¬ after «rabbi-yehudah-b-ilai» rich True other ↔ rich)) := by
  simp [after,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]

theorem open_cases (rich stored : Prop) :
    (after «shimon-bar-yochai» rich stored True ∧
     ¬ after «shimon-bar-yochai» rich stored False) ↔ rich ∧ ¬ stored := by
  simp [after,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»]

end Talmud.Removal
