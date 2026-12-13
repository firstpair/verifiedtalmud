import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Challah 4:4:1–2 and 4:5:4

Two cases about what individuals contribute or take. They are
independent arguments, with no inference between the passages.
-/

namespace Talmud.Contributions
open Catalog
set_option autoImplicit false

/-- DISPUTE: 4:4:2. Interpretations of Rabbi Eliezer on Jewish tenants
working for non-Jews in Syria. Rabbi Abbahu cites Rabbi Yoḥanan.
Rabbi Ḥalafta ben Shaul explains the obligation as a penalty. -/
inductive Reading where
  | hereditary | penalty

def reporter : Reading → Person
  | .hereditary => «rabbi-abahu»
  | .penalty => «rebbi-halaphta-b-shal»

def covers (r : Reading) (temporary : Bool) : Bool :=
  match r with
  | .hereditary => !temporary
  | .penalty => true

/-- SOURCE: 4:4:1. The field concerns tithes and the sabbatical year.
The second question concerns the number of dough portions in Syria.
The two components are distinct rulings, not two charges on one crop. -/
structure Practice where
  fieldDuty : Bool
  portions : Nat
  deriving DecidableEq

def position (sage : Person) (r : Reading) (temporary : Bool) (p : Practice) : Prop :=
  (sage = «rabban-gamliel» ∧ p = ⟨false, 2⟩) ∨
  (sage = «rabbi-eliezer-b-hyrcanus» ∧ p = ⟨covers r temporary, 1⟩)

theorem temporary_test (a b : Reading) (ha : reporter a = «rabbi-abahu»)
    (hb : reporter b = «rebbi-halaphta-b-shal») (temporary : Bool) :
    (∃ p, position «rabbi-eliezer-b-hyrcanus» a temporary p ∧
      position «rabbi-eliezer-b-hyrcanus» b temporary p) ↔ temporary = false := by
  cases a <;> cases b <;> cases temporary <;>
    simp [position, covers, reporter, «rabbi-abahu», «rebbi-halaphta-b-shal»,
      «rabbi-eliezer-b-hyrcanus», «rabban-gamliel»] at *

/-- MODELING: combine the field decision of the first authority with
the dough decision of the second as in the initial practice. -/
def combine (field dough : Person) (r : Reading) (temp : Bool) (p : Practice) : Prop :=
  ∃ x y, position field r temp x ∧ position dough r temp y ∧
    p = ⟨x.fieldDuty, y.portions⟩

theorem mixed_matches_one (r : Reading) (temp : Bool) (p : Practice)
    (h : combine «rabban-gamliel» «rabbi-eliezer-b-hyrcanus» r temp p) :
    (∃ sage, position sage r temp p) ↔
      reporter r = «rabbi-abahu» ∧ temp = true := by
  obtain ⟨x,y,fx,dy,rfl⟩ := h
  simp [position, «rabban-gamliel», «rabbi-eliezer-b-hyrcanus»] at fx dy
  subst x
  subst y
  cases r <;> cases temp <;>
    simp [position, covers, reporter, «rabbi-abahu», «rebbi-halaphta-b-shal»]

theorem change_of_practice (r : Reading) (temp : Bool) (initial later : Practice)
    (h : combine «rabban-gamliel» «rabbi-eliezer-b-hyrcanus» r temp initial)
    (k : position «rabban-gamliel» r temp later) :
    initial.fieldDuty = later.fieldDuty ∧ later.portions = initial.portions + 1 := by
  obtain ⟨x,y,fx,dy,rfl⟩ := h
  simp [position, «rabban-gamliel», «rabbi-eliezer-b-hyrcanus»] at fx dy k
  subst x
  subst y
  subst later
  exact ⟨rfl, rfl⟩

/-- MODELING: arbitrary list of tenants, one Boolean per tenancy.
Count affected tenancies, without assumptions about yields. -/
def affected (r : Reading) (tenants : List Bool) : Nat :=
  (tenants.filter (covers r)).length

theorem excess_is_temporary (a b : Reading) (ha : reporter a = «rabbi-abahu»)
    (hb : reporter b = «rebbi-halaphta-b-shal») (tenants : List Bool) :
    affected b tenants = affected a tenants + tenants.count true := by
  cases a <;> cases b <;>
    simp [reporter, «rabbi-abahu», «rebbi-halaphta-b-shal»] at ha hb
  induction tenants with
  | nil => rfl
  | cons t ts ih =>
    unfold affected at *
    cases t <;> simp [List.filter_cons, covers] at * <;> omega

/-- SOURCE: 4:5:4. The first sage in each pair withdraws a request
made to his companion. MODELING: a finite stock of removable pieces,
one per request, with no replenishment. Stock sizes are hypothetical. -/
def scene (sage companion : Person) (fence load : Nat) : Option Nat :=
  if sage = «rabbi-eliezer-b-hyrcanus» ∧ companion = «simeon-b-cahana» then some fence
  else if sage = «rav-zera» ∧ companion = «rabbi-haggai» then some load
  else none

def left (stock requests : Nat) : Nat := stock - requests

theorem collective_risk (fence load n : Nat) :
    (∃ s, scene «rabbi-eliezer-b-hyrcanus» «simeon-b-cahana» fence load = some s ∧
      0 < left s 1 ∧ left s n = 0) ↔ 1 < fence ∧ fence ≤ n := by
  simp [scene, left]
  omega

theorem last_request (fence load n : Nat) :
    (∃ s, scene «rav-zera» «rabbi-haggai» fence load = some s ∧
      0 < left s n ∧ left s (n+1) = 0) ↔ load = n+1 := by
  simp [scene, left, «rav-zera», «rabbi-eliezer-b-hyrcanus»]
  omega

theorem repeated_taking (fence load a b x y : Nat)
    (hx : scene «rabbi-eliezer-b-hyrcanus» «simeon-b-cahana» fence load = some x)
    (hy : scene «rav-zera» «rabbi-haggai» fence load = some y) :
    (left (left x a) b = 0 ∧ left (left y a) b = 0) ↔
      max fence load ≤ a+b := by
  simp [scene, «rav-zera», «rabbi-eliezer-b-hyrcanus»] at hx hy
  unfold left
  omega

end Talmud.Contributions
