import VerifiedTalmud.Catalog

namespace Talmud.PurchaseAge
open Catalog
set_option autoImplicit false

/-! Bekhorot 56a. SOURCE: Rabbi Elazar's reply to Rabbi
Shimon ben Elyakim treats entry into the tithe pen as relevant.
DISPUTE: ordinary eligibility versus anticipation after birth.
MODELING: day zero is before birth, day one the day of birth.
This models the purchase exclusion, not the full tithe law. -/
inductive Entry where | ordinary | early
def position : Entry → Person
  | .ordinary => «rabbi-elazar-b-pedat»
  | .early => «rabbi-shimon-b-yehudah»

def starts : Entry → Nat | .ordinary => 8 | .early => 1

def excluded (e : Entry) (day : Nat) := starts e ≤ day

theorem disputed_days (v w : Entry) (d : Nat)
    (h : position v = «rabbi-elazar-b-pedat»)
    (k : position w = «rabbi-shimon-b-yehudah») :
    (¬ (excluded v d ↔ excluded w d)) ↔ 1 ≤ d ∧ d < 8 := by
  cases v <;> cases w <;>
    simp [position,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-yehudah»,excluded,starts] at *
  omega

theorem prenatal_only (d : Nat) :
    (∀ e, ¬ excluded e d) ↔ d = 0 := by
  constructor
  · intro h
    have k := h .early
    simp [excluded,starts] at k
    omega
  · intro h e
    cases e <;> simp [excluded,starts,h]

def challenge (p : Person) (e : Entry) :=
  (p = «rabbi-shimon-b-eliyakim» ∧ ∀ d, 0 < d → d < 8 → excluded e d) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬ excluded e 0)

theorem baraita_selects (e : Entry) :
    challenge «rabbi-shimon-b-eliyakim» e ↔ position e = «rabbi-shimon-b-yehudah» := by
  cases e <;> simp [challenge,«rabbi-shimon-b-eliyakim»,«rabbi-yochanan-b-napacha»,excluded,starts,position,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-yehudah»]
  exact ⟨1,by decide⟩
  omega

theorem no_prenatal_inference :
    ∃ e, challenge «rabbi-shimon-b-eliyakim» e ∧ challenge «rabbi-yochanan-b-napacha» e := by
  exact ⟨.early,(baraita_selects _).mpr rfl,Or.inr ⟨rfl,by simp [excluded,starts]⟩⟩

def retained (e : Entry) : List Nat → Nat
  | [] => 0
  | d :: ds => (if d < starts e then 1 else 0) + retained e ds

def young : List Nat → Nat
  | [] => 0
  | d :: ds => (if 1 ≤ d ∧ d < 8 then 1 else 0) + young ds

theorem lost_between (days : List Nat) :
    retained .ordinary days = retained .early days + young days := by
  induction days with
  | nil => rfl
  | cons d ds ih =>
    simp only [retained,young]
    (repeat' split) <;> simp only [starts] at * <;> omega

theorem prenatal_batch (e : Entry) (size : Nat) :
    retained e (List.replicate size 0) = size := by
  induction size with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, retained, ih]
    cases e <;> simp [starts,Nat.add_comm]

end Talmud.PurchaseAge
