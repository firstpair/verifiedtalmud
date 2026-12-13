import VerifiedTalmud.Catalog

namespace Talmud.RetrospectiveDay
open Catalog
set_option autoImplicit false

/-! Niddah 1:5:1–3. Ritual time of impurity only.
"Exact" means no retroactive extension to the preceding day.
Model the cited cases, not a physiology or a clinical test. -/
inductive View where | general | special
def spokenBy : View → Person × Option Person
  | .general => («rav»,some «rabbi-yochanan-b-napacha»)
  | .special => («shmuel-(amora)»,none)

/-- Only the first and second observations in the opening rule.
The force exception qualifies the first observation. -/
def exactTime (v : View) (pregnantOrNursing second forcedFirst : Prop) :=
  (v = .special ∧ pregnantOrNursing) ∨ ¬ second ∨ forcedFirst

theorem disagreement (v w : View)
    (g : spokenBy v = («rav»,some «rabbi-yochanan-b-napacha»))
    (s : spokenBy w = («shmuel-(amora)»,none)) (p b f : Prop) :
    (¬ (exactTime v p b f ↔ exactTime w p b f)) ↔ p ∧ b ∧ ¬ f := by
  cases v <;> cases w <;> simp [spokenBy,exactTime] at *

theorem forced_first (p f : Prop) :
    (∀ v, exactTime v p True f) ↔ f := by
  constructor
  · intro h
    simpa [exactTime] using h .general
  · exact fun h _ => Or.inr (Or.inr h)

/-- The two cases presented in the objection, after pregnancy
is recognized and after repeated occurrences and a hiatus. -/
inductive Example where | recognized | afterBreak
  deriving DecidableEq

def lenient (p : Person) (c : Example) :=
  (p = «rabbi-meir» ∧ c = .recognized) ∨ (p = «rabbi-yose-b-chalafta» ∧ c = .afterBreak)

theorem complementary (c : Example) :
    lenient «rabbi-meir» c ↔ ¬ lenient «rabbi-yose-b-chalafta» c := by
  cases c <;> simp [lenient,«rabbi-meir»,«rabbi-yose-b-chalafta»]

/-- The hypothetical extension being challenged, not the
historical ruling attributed to Meir. -/
def extended (v : View) (c : Example) := lenient «rabbi-meir» c ∨ v = .special

theorem need_second (v : View) :
    (∃ c, lenient «rabbi-yose-b-chalafta» c ∧ ¬ extended v c) ↔
      spokenBy v = («rav»,some «rabbi-yochanan-b-napacha») := by
  constructor
  · rintro ⟨c,_,h⟩
    cases v
    · rfl
    · exact False.elim (h (Or.inr rfl))
  · intro h
    cases v <;> simp [spokenBy] at h
    exact ⟨.afterBreak,by simp [extended,lenient,«rabbi-meir»,«rabbi-yose-b-chalafta»]⟩

theorem same_apparent_result (c : Example) :
    extended .special c ↔ lenient «rabbi-meir» c ∨ lenient «rabbi-yose-b-chalafta» c := by
  rw [complementary]
  simp [extended]
  grind

theorem third_boundary (observation : Nat) :
    (¬ (observation ≤ 3 ↔ observation < 3)) ↔ observation = 3 := by
  omega

end Talmud.RetrospectiveDay
