import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:4:5–7. Separate prospective permission from completed
validity. The next two paragraphs concern produce with definite obligations.
MODEL: distinct event times, and only the order test for the two tithes.
-/

namespace Talmud.TitheOrdering
open Catalog

def passes (teacher : Person) (completed : Prop) (first second : Nat) :=
  (teacher = «rabbi-yehoshua-b-levi» ∧ (first < second ∨ completed)) ∨
  teacher = «rabbi-yochanan-b-napacha»

theorem witness (done : Prop) (x y : Nat) (h : x ≠ y) :
    (passes «rabbi-yochanan-b-napacha» done x y ∧
      ¬passes «rabbi-yehoshua-b-levi» done x y) ↔ ¬done ∧ y < x := by
  simp [passes, «rabbi-yochanan-b-napacha», «rabbi-yehoshua-b-levi»]
  grind

def reports (speaker : Person) (test : Prop → Nat → Nat → Prop) :=
  speaker = «rebbi-jacob-b-aha-b-idi» ∧ test = passes «rabbi-yehoshua-b-levi»

theorem noTimingBlindRule (test : Prop → Nat → Nat → Prop)
    (h : reports «rebbi-jacob-b-aha-b-idi» test) :
    ¬ ∃ f : Nat → Nat → Prop, ∀ d x y, test d x y ↔ f x y := by
  rintro ⟨f, eq⟩
  have early := eq False 2 1
  have late := eq True 2 1
  rw [h.2] at early late
  simp [passes, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»] at early late
  grind

def designates (owner : Person) (first second : Nat) :=
  owner = «rebbi-yossi-b-shaul» ∧ second < first

theorem designationCompatible (first second : Nat)
    (h : designates «rebbi-yossi-b-shaul» first second) :
    ∃ liftFirst liftSecond : Nat, first < liftFirst ∧ second < liftSecond ∧
      liftFirst < liftSecond := by
  unfold designates at h
  exact ⟨first+1, first+2, by omega, by omega, by omega⟩

def sufficient (questioner : Person) (reuse : Prop) (batches figs : Nat) :=
  questioner = «rav-sheshet» ∧ 2*batches ≤ figs ∧
    (reuse ∨ 100*figs ≥ (200+20+1)*batches)

theorem gap (budget : Nat) :
    (sufficient «rav-sheshet» True 1 budget ∧
    ¬sufficient «rav-sheshet» False 1 budget) ↔ budget = 2 := by
  simp [sufficient]
  omega

theorem repeatedDeficit (batches whole : Nat) :
    sufficient «rav-sheshet» False batches (2*batches+whole) ↔
      100*whole ≥ 21*batches := by
  simp [sufficient]
  omega

end Talmud.TitheOrdering
