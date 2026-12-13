import VerifiedTalmud.Catalog

namespace Talmud.PressedAppearance
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 3:2:1–3.
MODELING: For a dried fig, Saul supplies two ways an apparent pressing state can be misleading. Allow ordinary matches as a separate assumption. Use a strict majority for the first rule. -/

def misleading (p : Person) (pressed appears : Bool) :=
  p = «rebbi-saul» ∧ ((pressed = true ∧ appears = false) ∨
    (pressed = false ∧ appears = true))

theorem bothErrors (a : Bool) : misleading «rebbi-saul» (!a) a := by
  cases a <;> simp [misleading]

theorem cannotRecover (a : Bool) :
    ¬ ∃ classify : Bool → Bool, ∀ p, (p = a ∨ misleading «rebbi-saul» p a) →
      classify a = p := by
  rintro ⟨f,h⟩
  have e := (h a (Or.inl rfl)).symm.trans (h (!a) (Or.inr (bothErrors a)))
  cases a <;> contradiction

theorem countShift (pressed pending total : Nat) (h : 2*pressed ≤ total) :
    total < 2*(pressed + pending) ↔ total - 2*pressed < 2*pending := by
  omega

theorem anySample (n : Nat) (positive : 0 < n) (visible : Fin n → Bool) :
    ¬ ∃ decode : (Fin n → Bool) → (Fin n → Bool),
      ∀ actual : Fin n → Bool, (∀ i, actual i = visible i ∨
        misleading «rebbi-saul» (actual i) (visible i)) → decode visible = actual := by
  rintro ⟨f,good⟩
  have normal := good visible (fun _ => Or.inl rfl)
  have reversed := good (fun i => !(visible i)) (fun _ => Or.inr (bothErrors _))
  have h := congrFun (normal.symm.trans reversed) ⟨0,positive⟩
  change visible ⟨0,positive⟩ = !(visible ⟨0,positive⟩) at h
  cases e : visible ⟨0,positive⟩ <;> simp [e] at h

end Talmud.PressedAppearance
