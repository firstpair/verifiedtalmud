import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 27b:5. Eliezer at 27b:4 extends the first-day lulav ownership rule to the sukkah. The Sages allow borrowing, excluding theft in 27b:6.
MODEL: separate title and authorized use. Test the English commentary's peruta argument for an arbitrary number of residents.
-/
namespace Talmud.SharedShelter
open Catalog

def meets (v : Person) (stake : Nat) := v = «rabbi-eliezer-b-hyrcanus» ∧ 1≤stake

def common (authorized : Prop) (stake : Nat) := 1≤stake ∨ authorized

theorem distinction (a : Prop) (n : Nat) :
    (common a n ∧ ¬meets «rabbi-eliezer-b-hyrcanus» n) ↔ a ∧ n=0 := by
  simp [common,meets]
  grind

theorem equalShares (value people : Nat) (p : 0 < people) :
    meets «rabbi-eliezer-b-hyrcanus» (value / people) ↔ people ≤ value := by
  unfold meets
  rw [Nat.le_div_iff_mul_le p]
  simp

theorem capacity (n total : Nat) :
    (∃ stakes : List Nat, stakes.length=n ∧ stakes.sum ≤ total ∧
      ∀ s ∈ stakes, meets «rabbi-eliezer-b-hyrcanus» s) ↔ n ≤ total := by
  constructor
  · rintro ⟨l,rfl,h,k⟩
    apply Nat.le_trans _ h
    clear h
    induction l with
    | nil => simp
    | cons a l ih =>
      have h := (k a (by simp)).2
      have t := ih (fun x hx => k x (by simp [hx]))
      simp
      omega
  · intro h
    exact ⟨List.replicate n 1,by simp [meets,h]⟩

end Talmud.SharedShelter
