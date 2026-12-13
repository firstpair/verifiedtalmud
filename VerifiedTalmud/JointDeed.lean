import VerifiedTalmud.Catalog

namespace Talmud.JointDeed
open Catalog
set_option autoImplicit false

/-! Makkot 1:7:3. In the report that assigns the positions,
one signed gift covers two beneficiaries. Generalize the number
of beneficiaries for consequences of the two scopes of validity. -/
inductive UnitOfProof where | entire | several

def attribution : UnitOfProof → Person × Person
  | .entire => («rabbi-abun-jerusalem»,«rabbi-yochanan-b-napacha»)
  | .several => («rabbi-abun-jerusalem»,«rabbi-shimon-b-lakish»)

def effective {ι : Type} (u : UnitOfProof) (ok : ι → Prop) (x : ι) :=
  ok x ∧ (u = .entire → ∀ y, ok y)

theorem precise_loss {ι : Type} (v w : UnitOfProof)
    (a : attribution v = («rabbi-abun-jerusalem»,«rabbi-yochanan-b-napacha»))
    (b : attribution w = («rabbi-abun-jerusalem»,«rabbi-shimon-b-lakish»))
    (ok : ι → Prop) (x : ι) :
    (effective w ok x ∧ ¬ effective v ok x) ↔ ok x ∧ ∃ y, ¬ ok y := by
  cases v <;> cases w <;>
    simp [attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,effective] at *
  grind

theorem propagate {ι : Type} (v : UnitOfProof)
    (h : attribution v = («rabbi-abun-jerusalem»,«rabbi-yochanan-b-napacha»))
    (ok : ι → Prop) (x y : ι) :
    effective v ok x ↔ effective v ok y := by
  cases v <;> simp [attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,effective] at *
  grind

theorem unaffected {ι : Type} (v : UnitOfProof)
    (h : attribution v = («rabbi-abun-jerusalem»,«rabbi-shimon-b-lakish»))
    (ok later : ι → Prop) (x : ι) (same : ok x ↔ later x) :
    effective v ok x ↔ effective v later x := by
  cases v <;> simp [attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,effective] at *
  exact same

/-- The Mishnah's disqualification of an entire *set of
witnesses* can operate locally for each beneficiary. -/
def sound {ι : Type} (eligible : ι → Bool → Prop) (recipient : Bool) :=
  ∀ witness, eligible witness recipient

theorem witnesses_not_recipients (n : Nat) (h : 0 < n) :
    ∃ eligible : Fin n → Bool → Prop,
      effective .several (sound eligible) true ∧ ¬ effective .several (sound eligible) false ∧
      ¬ effective .entire (sound eligible) true := by
  let eligible : Fin n → Bool → Prop := fun i x => x = true ∨ i.val ≠ 0
  have bad : ¬ sound eligible false := by
    intro k
    have := k ⟨0,h⟩
    simp [eligible] at this
  exact ⟨eligible,⟨fun _ => Or.inl rfl,by simp⟩,fun k => bad k.1,fun k => bad (k.2 rfl false)⟩

theorem no_loss_of_both (ok : Bool → Prop) :
    (∀ x, effective .several ok x ∧ ¬ effective .entire ok x) → False := by
  intro h
  exact (h true).2 ⟨(h true).1.1,fun _ x => (h x).1.1⟩

end Talmud.JointDeed
