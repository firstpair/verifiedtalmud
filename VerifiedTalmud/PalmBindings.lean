import VerifiedTalmud.Catalog
/-! Jerusalem Sukkah 3:8:1. MODEL: distinguish the functional tie from
a visible ornament. Restrict materials to palm and ordinary cord.
Keep Rabbi Akiva's reported observation separate from the school lists. -/
namespace Talmud.PalmBindings
open Catalog

def permits (p : Person) (palm : Bool) :=
  p = «rabbi-meir» ∨ (p = «rabbi-yehudah-b-ilai» ∧ palm = true)

theorem test (palm : Bool) :
    (permits «rabbi-meir» palm ∧ ¬ permits «rabbi-yehudah-b-ilai» palm) ↔ palm = false := by
  simp [permits,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

structure Binding where
  gold : Bool
  palm : Bool

def consistent (p : Person) (visible : Bool) :=
  ∃ b : Binding, b.gold = visible ∧ permits p b.palm

theorem surface (g : Bool) :
    consistent «rabbi-meir» g ∧ consistent «rabbi-yehudah-b-ilai» g := by
  exact ⟨⟨⟨g,true⟩,rfl,Or.inl rfl⟩,⟨⟨g,true⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem hidden (f : Bool → Prop) :
    ¬ ∀ b : Binding, f b.gold ↔ permits «rabbi-yehudah-b-ilai» b.palm := by
  intro h
  have a := h ⟨true,true⟩
  have b := h ⟨true,false⟩
  simp [permits,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at a b; contradiction

inductive Verse | start | finish | save | succeed
  deriving DecidableEq
def school (extra : Bool) (v : Verse) := v ≠ .succeed ∨ extra = true
def saw (w p : Person) (v : Verse) :=
  w = «rabbi-akiva» ∧ (p = «rabban-gamliel» ∨ p = «rabbi-yehoshua-b-hananyah») ∧ v = .save

theorem pair (v : Verse) :
    saw «rabbi-akiva» «rabban-gamliel» v ↔ saw «rabbi-akiva» «rabbi-yehoshua-b-hananyah» v := by
  simp [saw]

theorem shared (v : Verse) (h : saw «rabbi-akiva» «rabban-gamliel» v) :
    school true v ∧ school false v := by
  simp [saw] at h; simp [school,h]

theorem gap (v : Verse) :
    (school true v ∧ school false v ∧ ¬ saw «rabbi-akiva» «rabbi-yehoshua-b-hananyah» v) ↔
    v = .start ∨ v = .finish := by
  cases v <;> simp [school,saw]

theorem extra (v : Verse) :
    (school true v ∧ ¬ school false v) ↔
      v = .succeed ∧ ¬ saw «rabbi-akiva» «rabban-gamliel» v := by
  cases v <;> simp [school,saw]
end Talmud.PalmBindings
