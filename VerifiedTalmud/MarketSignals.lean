import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:7:1–2.
MODEL: Treat price and presentation as separate issues. Compare the
minimum constraints supplied by the named cases, without assuming a
particular material or technique in the difficult Eudaimon anecdote.
-/

namespace Talmud.MarketSignals
open Catalog

def unchallenged (teacher : Person) (market asked : Nat) (gifts : Bool) : Prop :=
  teacher = «rabbi-yehudah-b-ilai» ∧ market ≤ asked ∧ gifts = false

theorem disputedStrategies (m a : Nat) (g : Bool) :
    ¬ unchallenged «rabbi-yehudah-b-ilai» m a g ↔ a < m ∨ g = true := by
  cases g <;> simp [unchallenged]

theorem cuts (m discount : Nat) :
    unchallenged «rabbi-yehudah-b-ilai» m (m-discount) false ↔
    discount = 0 ∨ m = 0 := by
  simp [unchallenged]
  omega

/-- Only doing nothing, cleaning the entire lot, or cleaning the
    visible top alone. Assume the top is a proper nonempty part. -/
def conservative (teacher : Person) (cleaned : Nat) : Prop :=
  teacher = «abba-shaul» ∧ cleaned = 0

def permissive (cleaned lot : Nat) : Prop := cleaned = 0 ∨ cleaned = lot

theorem wholeLot (c n : Nat) :
    (permissive c n ∧ ¬ conservative «abba-shaul» c) ↔ c = n ∧ 0 < n := by
  simp [permissive,conservative]
  omega

theorem deceptiveTop (c n : Nat) (hc : 0 < c) (hn : c < n) :
    ¬ permissive c n ∧ ¬ conservative «abba-shaul» c := by
  simp [permissive,conservative]
  omega

/-- A rule assigning a single verdict to every appearance-related
    treatment cannot preserve both narrated responses. -/
abbrev objection (questioner merchant : Person) (allowed : Bool) : Prop :=
  questioner = «rabbi-yaakov-b-acha» ∧ merchant = «rebbi-eudaimon-the-salt-dealer» ∧
  allowed = false

abbrev approval (questioner respondent : Person) (allowed : Bool) : Prop :=
  ((questioner = «rav-zera» ∧ respondent = «rabbi-abahu») ∨
   (questioner = «rabbi-abahu» ∧ respondent = «rabbi-yose-b-chanina»)) ∧ allowed = true

theorem noSingleVerdict :
    ¬ ∃ b, objection «rabbi-yaakov-b-acha» «rebbi-eudaimon-the-salt-dealer» b ∧
      approval «rav-zera» «rabbi-abahu» b := by
  decide

/-- Test any rule that classifies a practice by a single feature.
    This does not impose any particular explanation of that feature. -/
theorem separateCases {α : Type} (rule : α → Bool) (food flax shawls : α)
    (hf : objection «rabbi-yaakov-b-acha» «rebbi-eudaimon-the-salt-dealer» (rule food))
    (hx : approval «rav-zera» «rabbi-abahu» (rule flax))
    (hs : approval «rabbi-abahu» «rabbi-yose-b-chanina» (rule shawls)) :
    food ≠ flax ∧ food ≠ shawls ∧ ((∀ a b, rule a = rule b → a = b) → flax = shawls) := by
  refine ⟨?_,?_,fun h => h _ _ (hx.2.trans hs.2.symm)⟩
  · intro e
    exact Bool.false_ne_true (hf.2.2.symm.trans ((congrArg rule e).trans hx.2))
  · intro e
    exact Bool.false_ne_true (hf.2.2.symm.trans ((congrArg rule e).trans hs.2))

end Talmud.MarketSignals
