import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:5:4–5.
MODEL: Two separate arguments for payment, each with its own premises.
Only the witnessed loan and the special oral gift under discussion.
Do not infer a historical payment or a fixed sum for the instruction.
-/

namespace Talmud.GenivaGift
open Catalog

def debt (teacher : Person) (land continuous : Bool) : Prop :=
  teacher = «rabbi-yochanan-b-napacha» ∧ land = true ∧ continuous = true

theorem debtWindow (l c : Bool) :
    (debt «rabbi-yochanan-b-napacha» l c ∧ ¬ debt «rav» l c) ↔
    l = true ∧ c = true := by
  cases l <;> cases c <;> unfold debt <;> decide

def gift (reporter donor : Person) (extendLifetime : Bool) (delivery death : Nat) : Prop :=
  reporter = «rebbi-isaac-atoshiyya» ∧ donor = «geniva» ∧
    (extendLifetime = true → delivery < death)

theorem testAnalogy (d e : Nat) :
    (gift «rebbi-isaac-atoshiyya» «geniva» false d e ∧
    ¬ gift «rebbi-isaac-atoshiyya» «geniva» true d e) ↔ e ≤ d := by
  simp [gift]

theorem afterDeath (e : Nat) :
    ∃ d, e < d ∧ gift «rebbi-isaac-atoshiyya» «geniva» false d e ∧
    ¬ gift «rebbi-isaac-atoshiyya» «geniva» true d e := by
  exact ⟨e+1,by omega,(testAnalogy _ _).mpr (by omega)⟩

def basis (teacher reporter donor : Person) (l c extend : Bool) (d e : Nat) :=
  debt teacher l c ∨ gift reporter donor extend d e

theorem decisive (l c : Bool) (d e : Nat) :
    (basis «rabbi-yochanan-b-napacha» «rebbi-isaac-atoshiyya» «geniva» l c false d e ∧
    ¬ basis «rabbi-yochanan-b-napacha» «rebbi-isaac-atoshiyya» «geniva» l c true d e) ↔
    e ≤ d ∧ (l = false ∨ c = false) := by
  cases l <;> cases c <;> simp [basis,debt,gift]

theorem independent (e : Nat) :
    gift «rebbi-isaac-atoshiyya» «geniva» false (e+1) e ∧
      ¬ debt «rav» true true ∧ ¬ debt «rabbi-yochanan-b-napacha» false true := by
  simp [gift,debt,«rav»,«rabbi-yochanan-b-napacha»]

end Talmud.GenivaGift
