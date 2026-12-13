import VerifiedTalmud.Catalog
/-! Sukkah 54b:11–13, 55a:1. SOURCE: Rav Safra reads
displacement as precedence. MODEL: the two public signs have
possibly overlapping audiences. No assumption of universal reach. -/
namespace Talmud.NewMoonSignals
open Catalog

inductive Song | moon | sabbath deriving DecidableEq

def order (via : Person) (songs : List Song) :=
  via=«rav-safra» ∧ songs=[.moon,.sabbath]

theorem retain (s : List Song) (h : order «rav-safra» s) :
    s.head?=some .moon ∧ Song.sabbath ∈ s ∧ s.length=2 := by
  rw [h.2]
  decide

theorem noDeletion (s : List Song) (h : order «rav-safra» s) :
    ¬ order «rav-safra» (s.erase .sabbath) := by
  rw [h.2]
  unfold order
  decide

def informed {α : Type} (teacher : Person) (heard saw : α → Prop) (x : α) :=
  teacher=«rabbi-yochanan-b-napacha» ∧ (heard x ∨ saw x)

theorem adds {α : Type} (a b : α → Prop) :
    (∃ x, informed «rabbi-yochanan-b-napacha» a b x ∧ ¬ a x) ↔ ∃ x, b x ∧ ¬ a x := by
  simp [informed]
  grind

theorem redundant {α : Type} (a b : α → Prop) :
    (∀ x, informed «rabbi-yochanan-b-napacha» a b x ↔ a x) ↔ ∀ x, b x → a x := by
  simp [informed]

theorem twoSigns :
    ∃ a b : Bool → Prop, (∀ x, informed «rabbi-yochanan-b-napacha» a b x) ∧
      (∃ x, ¬ a x) ∧ (∃ x, ¬ b x) := by
  exact ⟨(· = true),(· = false),fun x => by cases x <;> simp [informed],
    ⟨false,by decide⟩,⟨true,by decide⟩⟩

theorem missed {α : Type} (a b : α → Prop) (x : α) :
    ¬ informed «rabbi-yochanan-b-napacha» a b x ↔ ¬ a x ∧ ¬ b x := by
  simp [informed,not_or]

end Talmud.NewMoonSignals
