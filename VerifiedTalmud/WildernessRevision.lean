import VerifiedTalmud.Catalog
/-! Chagigah 6a:16 and 6b:1–11. SOURCE: the closing instruction
removes Rabbi Yishmael from Abaye's proposed group. MODEL: represent
loss of evidence by none, separate from either affirmative opinion.
The procedure argument is tested for validity by counterexample. -/
namespace Talmud.WildernessRevision
open Catalog

def removal : List String := ["סמי", "מכאן", "ר'", "ישמעאל"]

inductive Kind | appearance | daily deriving DecidableEq

def assignment (reporter sage : Person) (revised : Bool) : Option Kind :=
  if reporter ≠ «abaye» then none
  else if sage = «rabbi-yishmael-b-elisha» ∧ revised=false then some .appearance
  else if sage = «rabbi-akiva» ∨ sage = «rabbi-yose-hagelili» then some .daily else none

theorem changed (p : Person) :
    assignment «abaye» p false ≠ assignment «abaye» p true ↔ p = «rabbi-yishmael-b-elisha» := by
  by_cases h : p=«rabbi-yishmael-b-elisha»
  · subst p; decide
  · simp [assignment,h]

theorem missing : assignment «abaye» «rabbi-yishmael-b-elisha» true = none ∧
    assignment «abaye» «rabbi-yishmael-b-elisha» false = some .appearance := by decide

theorem fixed (b : Bool) :
    assignment «abaye» «rabbi-akiva» b = some .daily ∧ assignment «abaye» «rabbi-yose-hagelili» b = some .daily := by
  cases b <;> decide

theorem preserved (p : Person) (b : Bool) :
    assignment «abaye» p b = some .daily ↔ p=«rabbi-akiva» ∨ p=«rabbi-yose-hagelili» := by
  by_cases h : p=«rabbi-yishmael-b-elisha»
  · subst p; cases b <;> decide
  · simp [assignment,h]; grind

def change (sage : Person) (before after : Bool) :=
  sage = «rabbi-yose-hagelili» ∧ before = false ∧ after = true

theorem challenge :
    ¬ (∀ p early late, change p early late → assignment «abaye» p true ≠ some .daily) := by
  intro h
  exact h «rabbi-yose-hagelili» false true (by simp [change]) (fixed true).2

theorem cannotTransfer (b : Bool) :
    assignment «abaye» «rabbi-yishmael-b-elisha» b ≠ assignment «abaye» «rabbi-yose-hagelili» b := by
  cases b <;> decide

theorem noConclusion (p : Person) (h : assignment «abaye» p false = some .appearance) :
    assignment «abaye» p true = none := by
  by_cases e : p=«rabbi-yishmael-b-elisha»
  · subst p; exact missing.1
  · simp [assignment,e] at h

end Talmud.WildernessRevision
