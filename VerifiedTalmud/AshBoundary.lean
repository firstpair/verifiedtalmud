import VerifiedTalmud.Catalog
/-! Meilah 9a:16–19, 9b:1–4. SOURCE: ashes of the heap still
on the altar. MODEL: use ordered integer times, with both transitions
inclusive. The ember argument is a distinct test about restoration. -/
namespace Talmud.AshBoundary
open Catalog

def subjectTo (p : Person) (ready removed now : Nat) :=
  (p = «rav» ∧ now < ready) ∨ (p = «rabbi-yochanan-b-napacha» ∧ now < removed)

theorem interval (r m t : Nat) :
    (subjectTo «rabbi-yochanan-b-napacha» r m t ∧ ¬ subjectTo «rav» r m t) ↔ r ≤ t ∧ t < m := by
  simp [subjectTo,«rav»,«rabbi-yochanan-b-napacha»]; omega

theorem prior (r m t : Nat) (h : r ≤ m) (a : t < r) :
    subjectTo «rav» r m t ∧ subjectTo «rabbi-yochanan-b-napacha» r m t := by
  exact ⟨Or.inl ⟨rfl,a⟩, Or.inr ⟨rfl,by omega⟩⟩

theorem coincide (r m : Nat) (h : r ≤ m) :
    (∀ t, subjectTo «rav» r m t ↔ subjectTo «rabbi-yochanan-b-napacha» r m t) ↔ r = m := by
  simp [subjectTo,«rav»,«rabbi-yochanan-b-napacha»]
  constructor
  · intro a; have := a r; omega
  · rintro rfl t; rfl

theorem delay (r m k : Nat) (h : r ≤ m) :
    (subjectTo «rabbi-yochanan-b-napacha» r m (r+k) ∧ ¬ subjectTo «rav» r m (r+k)) ↔ k < m-r := by
  rw [interval]; omega

-- After readiness, compare the proposed implications about substance.
def restore (p : Person) (onHeap ember : Prop) :=
  onHeap ∧ (p = «rabbi-yochanan-b-napacha» ∨ ember)

theorem location (ember : Prop) :
    ¬ restore «rav» False ember ∧ ¬ restore «rabbi-yochanan-b-napacha» False ember := by simp [restore]

theorem substance (onHeap : Prop) :
    (restore «rav» onHeap True ↔ restore «rabbi-yochanan-b-napacha» onHeap True) ∧
    ((restore «rabbi-yochanan-b-napacha» onHeap False ∧ ¬ restore «rav» onHeap False) ↔ onHeap) := by
  simp [restore,«rav»,«rabbi-yochanan-b-napacha»]

theorem coal_insufficient :
    (∀ here : Prop, restore «rav» here True ↔ restore «rabbi-yochanan-b-napacha» here True) ∧
    ¬ (∀ here ember : Prop, restore «rav» here ember ↔ restore «rabbi-yochanan-b-napacha» here ember) := by
  refine ⟨fun here => (substance here).1,?_⟩
  intro h; have := h True False
  simp [restore,«rav»,«rabbi-yochanan-b-napacha»] at this

theorem distinction (here ember : Prop) :
    ¬ (restore «rav» here ember ↔ restore «rabbi-yochanan-b-napacha» here ember) ↔ here ∧ ¬ ember := by
  simp [restore,«rav»,«rabbi-yochanan-b-napacha»]

end Talmud.AshBoundary
