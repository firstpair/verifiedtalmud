import VerifiedTalmud.Catalog

namespace Talmud.SurplusIncense
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Shekalim 4:3:1–3.
Track sacred value on the coins, building and surplus incense
in a common denomination. This is an accounting abstraction only. -/
structure Ledger where
  coins : Nat
  building : Nat
  incense : Nat

inductive Action where | release | redeem
  deriving DecidableEq

def action (a : Action) (q : Nat) (x y : Ledger) : Prop :=
  match a with
  | .release => x.coins = y.coins + q ∧ y.building = x.building + q ∧ x.incense = y.incense
  | .redeem => y.coins = x.coins + q ∧ x.incense = y.incense + q ∧ x.building = y.building

/-- The same coins have fixed face value. The second operation
requires room for the new sacred value on those coins. -/
structure Procedure where
  teacher : Person
  first : Action
  second : Action

def proposed : Procedure := ⟨«rebbi-simeon-b-carsana»,.release,.redeem⟩

def runs (r : Procedure) (cap q : Nat) (x z : Ledger) : Prop :=
  x.coins ≤ cap ∧ z.coins ≤ cap ∧ ∃ y, y.coins ≤ cap ∧
    action r.first q x y ∧ action r.second q y z

theorem net_change (q cap : Nat) (x z : Ledger) :
    runs proposed cap q x z ↔ x.coins ≤ cap ∧ q ≤ x.coins ∧
      z.coins = x.coins ∧ z.building = x.building + q ∧ z.incense + q = x.incense := by
  simp only [runs,action,proposed]
  constructor
  · rintro ⟨_,_,y,_,⟨_,_,_⟩,_,_,_⟩
    omega
  · rintro ⟨_,_,_,_,_⟩
    refine ⟨by omega,by omega,⟨x.coins-q,z.building,x.incense⟩,?_⟩
    simp
    omega

theorem must_release_first (r : Procedure) (author : r.teacher = «rebbi-simeon-b-carsana»)
    (other : r.first ≠ r.second) (q cap : Nat) (x z : Ledger)
    (full : x.coins = cap) (pos : 0 < q) (ok : runs r cap q x z) : r = proposed := by
  rcases r with ⟨p,a,b⟩
  change p = _ at author
  subst p
  obtain ⟨_,_,y,room,move,_⟩ := ok
  cases a <;> cases b <;> simp [action,proposed] at *
  omega

theorem both_orders (cap q : Nat) (x : Ledger) :
    ((∃ z, runs proposed cap q x z) ∧
     ∃ z, runs {proposed with first := .redeem, second := .release} cap q x z) ↔
    q ≤ x.coins ∧ x.coins + q ≤ cap ∧ q ≤ x.incense := by
  constructor
  · rintro ⟨⟨z,h⟩,w,_,_,y,room,move,_⟩
    rw [net_change] at h
    simp [action] at move
    omega
  · rintro ⟨_,_,_⟩
    let z : Ledger := ⟨x.coins,x.building+q,x.incense-q⟩
    refine ⟨⟨z,(net_change ..).mpr ?_⟩,z,?_,?_,⟨x.coins+q,x.building,x.incense-q⟩,?_⟩ <;>
      (try simp [action,z]) <;> omega

/-- 4:3:3. Compare the proposed criteria. Do not conclude that a
positive result on one criterion suffices for validity in general. -/
inductive Criterion where | preparation | funding
  deriving DecidableEq

def authority : Criterion → Person
  | .preparation => «rabbi-yose-b-chanina»
  | .funding => «rabbi-yehoshua-b-levi»

structure History where
  sacredAtStart : Bool
  privateNow : Bool
  chamberPurchase : Bool

def meets (v : Criterion) (h : History) : Prop :=
  match v with
  | .preparation => h.sacredAtStart = true
  | .funding => h.chamberPurchase = true

theorem competing_tests (a b : Criterion) (ha : authority a = «rabbi-yose-b-chanina»)
    (hb : authority b = «rabbi-yehoshua-b-levi») (h : History) :
    (meets b h ∧ ¬ meets a h) ↔ h.chamberPurchase ∧ h.sacredAtStart = false := by
  cases a <;> cases b <;>
    simp [authority,meets,«rabbi-yose-b-chanina»,«rabbi-yehoshua-b-levi»] at *

/-- Rabbi Hoshaia's artisan example. A private holding can be a
redeemed surplus previously prepared under sacred status. -/
def wages (h : History) := h.sacredAtStart ∧ h.privateNow

theorem private_origin_not_forced (v : Criterion) (hv : authority v = «rabbi-yose-b-chanina») :
    (∀ h, wages h → meets v h) ∧
    ∃ x y : History, wages x ∧ x.privateNow = y.privateNow ∧
      x.chamberPurchase = y.chamberPurchase ∧ ¬ meets v y := by
  cases v <;> simp [authority,«rabbi-yose-b-chanina»,«rabbi-yehoshua-b-levi»] at hv
  exact ⟨fun _ h => h.1, ⟨true,true,false⟩,⟨false,true,false⟩,
    ⟨rfl,rfl⟩,rfl,rfl,by simp [meets]⟩

/-- A purchase from the chamber after the wage payment does not
change the historical fact about preparation. -/
theorem purchase_changes_one_test (v : Criterion)
    (hv : authority v = «rabbi-yehoshua-b-levi») (x : History) :
    (¬ meets v x ∧ ∀ t, meets t {x with chamberPurchase := true}) ↔
      x.chamberPurchase = false ∧ x.sacredAtStart = true := by
  cases v <;> simp [authority,meets,«rabbi-yose-b-chanina»,«rabbi-yehoshua-b-levi»] at *
  intro _
  exact ⟨fun h => h .preparation,by intro h t; cases t <;> simp [h]⟩

end Talmud.SurplusIncense
