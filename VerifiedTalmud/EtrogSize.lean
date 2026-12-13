import VerifiedTalmud.Catalog

namespace Talmud.EtrogSize
open Catalog
set_option autoImplicit false

/-! The walnut variants concern equality at the lower boundary.
Do not import modern volume estimates or combine independent opinions. -/
inductive Text where | like | through

def size (p : Person) (t : Text) (nut egg x : Nat) :=
  (p = «rabbi-meir» ∧ (nut < x ∨ (t = .like ∧ x = nut))) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ egg ≤ x)

theorem readings (n e x : Nat) :
    size «rabbi-meir» .like n e x ∧ ¬size «rabbi-meir» .through n e x ↔ x = n := by
  have h : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [size,h]
  <;> omega

theorem implication (n e x : Nat) (h : n < e) (t : Text)
    (k : size «rabbi-yehudah-b-ilai» t n e x) : size «rabbi-meir» t n e x := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  exact Or.inl ⟨rfl,Or.inl (Nat.lt_of_lt_of_le h (k.resolve_left (fun l => d l.1)).2)⟩

theorem disagreement (n e x : Nat) :
    (∀ t, size «rabbi-meir» t n e x ∧ ¬size «rabbi-yehudah-b-ilai» t n e x) ↔
    n < x ∧ x < e := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  constructor
  · intro k
    have v := k .through
    simp [size,d,Ne.symm d] at v
    omega
  · intro k t
    simp [size,d,Ne.symm d,k.1]
    omega

theorem other_ground {α : Type} (ritual tithe : α → Prop) (x : α)
    (bad : ¬ritual x) (liable : tithe x) :
    ¬ (∀ a, ¬ritual a → ¬tithe a) ∧ ¬ ∃ f : Prop → Prop, (∀ a, f (ritual a) ↔ tithe a) ∧ ¬f False := by
  constructor
  · exact fun k => k x bad liable
  · rintro ⟨f,k,no⟩
    have v := (k x).mpr liable
    rw [show ritual x = False by exact propext (iff_false_intro bad)] at v
    exact no v

end Talmud.EtrogSize
