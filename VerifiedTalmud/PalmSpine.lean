import VerifiedTalmud.Catalog

namespace Talmud.PalmSpine
open Catalog

/- SOURCE: Jerusalem Sukkah 3:1:1,6.
MODELING: Restrict to the spread-leaf question. Maluk reports a
split spine is treated as spread leaves. This says nothing about
leaves broken away. Treat Judah’s tying direction as a requirement,
without inferring retrospective invalidity or a remedy for other defects. -/

def classified (via teacher : Person) (spine leaves : Prop) :=
  via = «rebbi-mallukh» ∧ teacher = «rabbi-yehoshua-b-levi» ∧ (spine ∨ leaves)

def complies (via teacher judge : Person) (spine leaves tied : Prop) :=
  judge = «rabbi-yehudah-b-ilai» ∧ (classified via teacher spine leaves → tied)

theorem addedCases (s l : Prop) :
    (classified «rebbi-mallukh» «rabbi-yehoshua-b-levi» s l ∧ ¬ l) ↔ s ∧ ¬ l := by
  unfold classified
  grind

theorem exactChange (s l tied : Prop) :
    ((l → tied) ∧ ¬ complies «rebbi-mallukh» «rabbi-yehoshua-b-levi»
      «rabbi-yehudah-b-ilai» s l tied) ↔ s ∧ ¬ l ∧ ¬ tied := by
  unfold complies classified
  grind

theorem inspection (s l : Prop) :
    (∀ t, complies «rebbi-mallukh» «rabbi-yehoshua-b-levi» «rabbi-yehudah-b-ilai»
      s l t ↔ (l → t)) ↔ (s → l) := by
  unfold complies classified
  constructor
  · intro k
    have := k l
    grind
  · intros
    grind

theorem noLeafOnlyTest :
    ¬ ∃ test : Prop → Prop → Prop, ∀ s l t,
      test l t ↔ complies «rebbi-mallukh» «rabbi-yehoshua-b-levi» «rabbi-yehudah-b-ilai» s l t := by
  rintro ⟨_,h⟩
  have := (h False False False).symm.trans (h True False False)
  simp [complies,classified] at this

theorem blanketTie (s l : Prop) :
    (∀ t, complies «rebbi-mallukh» «rabbi-yehoshua-b-levi» «rabbi-yehudah-b-ilai» s l t ↔ t) ↔
    s ∨ l := by
  constructor
  · intro h
    have := h False
    simp [complies,classified] at this
    grind
  · intro h t
    simp [complies,classified,h]

end Talmud.PalmSpine
