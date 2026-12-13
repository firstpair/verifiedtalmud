import VerifiedTalmud.Catalog

namespace Talmud.AuthorityCounts
open Catalog

/- SOURCE: Jerusalem Niddah 1:2:1–2. The reports distinguish how many
authorities were heard from how many people repeat them. MODELING:
Use weak comparison for an admissible choice. A tie permits a change
without explaining why anyone changed his view. -/

structure Report where
  tellers : Nat
  sources : Nat

def admissible (selected : Person) (e j : Report) :=
  (selected = Person.eliezer ∧ j.sources ≤ e.sources) ∨
  (selected = «rabbi-yehoshua-b-hananyah» ∧ e.sources ≤ j.sources)

theorem change (e j : Report) :
    (admissible «rabbi-yehoshua-b-hananyah» e j ∧ admissible Person.eliezer e j)
      ↔ e.sources = j.sources := by
  simp [admissible,Person.eliezer,«rabbi-yehoshua-b-hananyah»]
  omega

theorem alternatives (e j : Report) (he : 1 ≤ e.sources ∧ e.sources ≤ 2)
    (first : admissible «rabbi-yehoshua-b-hananyah» e j)
    (later : admissible Person.eliezer e j) :
    (e.sources = 1 ∧ j.sources = 1) ∨ (e.sources = 2 ∧ j.sources = 2) := by
  have := (change e j).mp ⟨first,later⟩
  omega

theorem moreTellers (n : Nat) :
    admissible Person.eliezer ⟨1,2⟩ ⟨n+2,1⟩ ∧
    ¬ admissible «rabbi-yehoshua-b-hananyah» ⟨1,2⟩ ⟨n+2,1⟩ := by
  simp [admissible,Person.eliezer,«rabbi-yehoshua-b-hananyah»]

theorem noHeadcount :
    ¬ ∃ f : Nat → Nat → Prop, ∀ e j : Report,
      f e.tellers j.tellers ↔ admissible Person.eliezer e j := by
  rintro ⟨f,k⟩
  have yes := (k ⟨1,2⟩ ⟨2,1⟩).mpr (moreTellers 0).1
  have no := (k ⟨1,1⟩ ⟨2,2⟩).mp yes
  simp [admissible,Person.eliezer,«rabbi-yehoshua-b-hananyah»] at no

end Talmud.AuthorityCounts
