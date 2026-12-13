import VerifiedTalmud.Catalog
/-! Bava Batra 91b:12. SOURCE: the Hebrew phrase for Solomon
relative to Ruth. MODEL: parse the kinship words and propagate the
number of parent-child links. No dates, lifespans or crown transfers
are inferred from the homily. -/
namespace Talmud.RoyalGenerations
open Catalog

def kin : List String := ["בן", "בנו", "של", "בן", "בנה"]

def steps : List String → Option Nat
  | [] => some 0
  | w::ws => if w ∈ ["בן","בנו","בנה"] then (steps ws).map Nat.succ
             else if w = "של" then steps ws else none

def lineage (a b : Person) (ws : List String) (n : Nat) :=
  a = «ruth» ∧ b = «king-solomon» ∧ steps ws = some n

theorem parse : lineage «ruth» «king-solomon» kin 4 := by unfold lineage; decide

theorem join (a b : List String) :
    steps (a++b) = (steps a).bind fun n => (steps b).map (n + ·) := by
  induction a with
  | nil => simp [steps]
  | cons w ws ih =>
    simp only [List.cons_append,steps,ih]
    split
    · cases steps ws <;> cases steps b <;> simp [Nat.succ_add]
    · split <;> simp

theorem unique (n : Nat) : lineage «ruth» «king-solomon» kin n ↔ n = 4 := by
  have h : steps kin = some 4 := by decide
  simp [lineage,h,eq_comm]

theorem midway (l r : List String) (h : l++r = kin)
    (n m : Nat) (a : steps l = some n) (b : steps r = some m) : n+m=4 := by
  apply (unique _).mp
  simp [lineage,←h,join,a,b]

theorem twoPairs (l r : List String) (h : l++r=kin)
    (a : steps l = some 2) (m : Nat) (b : steps r = some m) :
    lineage «ruth» «king-solomon» kin (2+m) ∧ m=2 := by
  have j := midway l r h _ _ a b
  exact ⟨(unique _).mpr j, by omega⟩

theorem omissions (n : Nat) (h : lineage «ruth» «king-solomon» kin n) : n ≠ kin.length := by
  rw [(unique n).mp h]
  decide

end Talmud.RoyalGenerations
