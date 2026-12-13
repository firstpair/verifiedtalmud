import VerifiedTalmud.Catalog

/-!
Tamid 33b:4–5. Distinguish the words quoted about Aaron from the
interpretive step in Rabbi Yehuda's argument. "Capped" leaves the
exact height unspecified. The categories express the instructions,
not measured positions of hands or the frontplate.
-/
namespace Talmud.Blessing
open Catalog

inductive Height | shoulders | overHead | capped | abovePlate
  deriving DecidableEq

def posture (teacher : Option Person) (temple high : Bool) : Height :=
  if !temple then .shoulders
  else if !high then .overHead
  else if teacher = some Person.yehuda then .abovePlate else .capped

def count (temple : Bool) : Nat := if temple then 1 else 3

theorem disagreement (temple high : Bool) :
    posture none temple high ≠ posture (some Person.yehuda) temple high ↔
    temple = true ∧ high = true := by
  cases temple <;> cases high <;> decide

theorem infer_from_disagreement (temple high : Bool)
    (h : posture none temple high ≠ posture (some Person.yehuda) temple high) :
    count temple = 1 ∧ high = true := by
  obtain ⟨rfl,rfl⟩ := (disagreement temple high).mp h
  decide

theorem uniform_three (temple high : Bool) :
    count temple = 3 ↔
    (posture none temple high = .shoulders ∧
      posture (some Person.yehuda) temple high = .shoulders) := by
  cases temple <;> cases high <;> decide

structure Event where
  priest : Person
  lifted : Bool
  blessed : Bool
  above : Bool
  coherent : above = true → lifted = true

def words (p : Person) (e : Event) : Prop :=
  e.priest = p ∧ e.lifted = true ∧ e.blessed = true

theorem height_unspecified (b : Bool) :
    ∃ e, words aaron e ∧ e.above = b := by
  exact ⟨⟨aaron,true,true,b,fun _ => rfl⟩, ⟨rfl,rfl,rfl⟩,rfl⟩

def consistent (e : Event) (h : Height) : Prop :=
  match h with
  | .abovePlate => e.above = true
  | .capped => e.above = false
  | _ => True

theorem both_readings :
    (∃ e, words aaron e ∧ consistent e (posture none true true)) ∧
    (∃ e, words aaron e ∧ consistent e (posture (some Person.yehuda) true true)) :=
  ⟨height_unspecified false, height_unspecified true⟩

theorem interpretive_step (e : Event) (h : words aaron e)
    (bridge : ∀ event : Event, event.priest = aaron → event.lifted = true → event.above = true) :
    consistent e (posture (some Person.yehuda) true true) ∧
      ¬ consistent e (posture none true true) := by
  change e.above = true ∧ ¬ e.above = false
  simp [bridge e h.1 h.2.1]
end Talmud.Blessing
