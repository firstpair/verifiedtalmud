import VerifiedTalmud.Catalog


namespace Talmud.ImprovedField
open Catalog
set_option autoImplicit false

/-! Do not infer advance permission from tolerance after sowing. -/
inductive Transfer where | inherited | bought
inductive Stage where | before | after
def allowed (k : Transfer) (s : Stage) :=
  k = .inherited ∨ s = .after

theorem stage_sensitive (k : Transfer) :
    allowed k .after ∧ ¬allowed k .before ↔ k = .bought := by
  cases k <;> simp [allowed]

theorem order (s : Stage) :
    (allowed .bought s → allowed .inherited s) ∧
    ((allowed .inherited s → allowed .bought s) ↔ s = .after) := by
  cases s <;> simp [allowed]

theorem no_single_rule :
    ¬ ∃ f : Transfer → Prop, ∀ k s, f k ↔ allowed k s := by
  rintro ⟨f,h⟩
  exact (stage_sensitive .bought).mpr rfl |>.2
    ((h .bought .before).mp ((h .bought .after).mpr (Or.inr rfl)))

/-- Separate knowledge of the earlier restriction from questioning
its continued scope. The second explanation retains both. -/
inductive Reading where | unaware | questioning
def explains (r : Reading) (k q : Person → Prop) (p : Person) :=
  match r with
  | .unaware => ¬k p
  | .questioning => k p ∧ q p

theorem hearing (k q : Person → Prop) :
    (∃ r, explains r k q «rabbi-yirmeyah») ↔
    (k «rabbi-yirmeyah» → q «rabbi-yirmeyah») := by
  constructor
  · rintro ⟨r,h⟩
    cases r <;> simp [explains] at h <;> grind
  · intro h
    by_cases e : k «rabbi-yirmeyah»
    · exact ⟨.questioning,e,h e⟩
    · exact ⟨.unaware,e⟩

end Talmud.ImprovedField
