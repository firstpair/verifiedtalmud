import VerifiedTalmud.Catalog

namespace Talmud.ReservedTithes
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Demai 6:2:9–13. Restrict the holding history
to the expressly discussed sale, resale to a third party and return.
Keep the separate fixed-term and perpetual clauses apart. -/
inductive Claim where | continuous | current
  deriving DecidableEq

def source : Claim → Person
  | .continuous => «rabbi-chiyya»
  | .current => «rabbi-oshaya»

structure History where
  sold : Bool
  back : Bool
  valid : back = true → sold = true

def reserved (v : Claim) (h : History) : Prop :=
  h.sold = false ∨ (h.back ∧ v = .current)

theorem only_return (v w : Claim) (a : source v = «rabbi-chiyya») (b : source w = «rabbi-oshaya»)
    (h : History) :
    (¬ (reserved v h ↔ reserved w h)) ↔ h.back = true := by
  have k := h.valid
  cases v <;> cases w <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»,reserved] at *
  grind

def possesses (h : History) := h.sold = false ∨ h.back

theorem ownership_insufficient (v : Claim) (a : source v = «rabbi-chiyya») :
    ¬ ∃ f : Prop → Prop, ∀ h, f (possesses h) ↔ reserved v h := by
  cases v <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»] at a
  rintro ⟨f,correct⟩
  have before := correct ⟨false,false,by simp⟩
  have after := correct ⟨true,true,by simp⟩
  simp [possesses,reserved] at before after
  contradiction

theorem ownership_suffices (v : Claim) (a : source v = «rabbi-oshaya») (h : History) :
    reserved v h ↔ possesses h := by
  cases v <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»,reserved,possesses] at *

/-- Fixed terms at 6:2:12 are exactly four and five years.
The objection concerns a change to one of the three listed uses. -/
inductive Term where | four | five | perpetual
  deriving DecidableEq

def active (term : Term) (elapsed : Nat) : Prop :=
  match term with
  | .four => elapsed < 4
  | .five => elapsed < 5
  | .perpetual => True

def veto (t : Term) (elapsed : Nat) := active t elapsed ∧ t ≠ .perpetual

theorem veto_not_entitlement (t : Term) (year : Nat) :
    (active t year ∧ ¬ veto t year) ↔ t = .perpetual := by
  cases t <;> simp [active,veto]

theorem term_evidence (t : Term) :
    (veto t 0 ∧ ¬ veto t 4) ↔ t = .four := by
  cases t <;> simp [active,veto]

/-- Rabbi Aḥa bar Ulla's award of a tenth in reeds.
Assume whole units and an exact division. No term length is
specified for the actual decision. -/
def award (reeds paid : Nat) := 10 * paid = reeds

theorem two_lots (a b : Nat) :
    ((∃ paid, award (a+b) paid) ∧ ¬ ∃ x y, award a x ∧ award b y) ↔
    a % 10 + b % 10 = 10 := by
  unfold award
  constructor
  · rintro ⟨⟨p,h⟩,no⟩
    apply Classical.byContradiction
    intro falseCase
    exact no ⟨a/10,b/10,by omega,by omega⟩
  · intro h
    refine ⟨⟨(a+b)/10,by omega⟩,?_⟩
    rintro ⟨x,y,_,_⟩
    omega

theorem actual_share_without_veto (reeds : Nat) :
    (∃ term elapsed paid, active term elapsed ∧ ¬ veto term elapsed ∧
      award reeds paid ∧ 0 < paid) ↔
      0 < reeds ∧ reeds % 10 = 0 := by
  unfold award
  constructor
  · rintro ⟨_,_,p,_,_,_,_⟩
    omega
  · intro h
    exact ⟨.perpetual,0,reeds/10,trivial,by simp [veto],by omega,by omega⟩

end Talmud.ReservedTithes
