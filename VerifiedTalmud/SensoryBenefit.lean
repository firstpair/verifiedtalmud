import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 5:3:4. Joshua ben Levi exempts smell, sight and sound from meilah. The Hebrew reads הריח, smell. The paired English has “taste”. The incense anecdote is also explicitly about smell.
MODEL: Compare coverage by the named list, not positive liability outside it.
-/
namespace Talmud.SensoryBenefit
open Catalog

inductive Sense where
  | smell | sight | sound | taste

def included (v : Person) (english : Bool) (s : Sense) :=
  v = «rabbi-yehoshua-b-levi» ∧
    (s = .sight ∨ s = .sound ∨ if english then s = .taste else s = .smell)

def anecdote (v : Person) (s : Sense) :=
  v = «rebbi-eliezer-b-dalgai» ∧ s = .smell

theorem invariant (s : Sense) :
    (included «rabbi-yehoshua-b-levi» false s ↔ included «rabbi-yehoshua-b-levi» true s) ↔
    s = .sight ∨ s = .sound := by
  cases s <;> simp [included]

theorem testimony (s : Sense) (h : anecdote «rebbi-eliezer-b-dalgai» s) :
    included «rabbi-yehoshua-b-levi» false s ∧ ¬ included «rabbi-yehoshua-b-levi» true s := by
  rw [h.2]
  simp [included]

theorem reverse (s : Sense) :
    (included «rabbi-yehoshua-b-levi» true s ∧ ¬ included «rabbi-yehoshua-b-levi» false s) ↔
    s = .taste := by
  cases s <;> simp [included]

end Talmud.SensoryBenefit
