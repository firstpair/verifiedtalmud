import VerifiedTalmud.Catalog

namespace Talmud.SandalRenewal
open Catalog

/- SOURCE: Shabbat 112b:3–7.
MODELING: Separate the four-strap reconciliation from the later cumulative renewal analogy. Count distinct repairs, without counting a second repair to the same material twice. Loss of original status is not complete purity. -/

def reading (speaker : Person) (outer other : Nat) :=
  speaker = «rav-yitzhak-b-yosef» ∧ outer = 2 ∧ outer+other = 4

def renewal (who : Person) (threshold old added : Nat) :=
  who = «rabbi-yochanan-b-napacha» ∧ threshold ≤ old+added

theorem distinct (other : Nat) :
    reading «rav-yitzhak-b-yosef» 2 other ↔ other = 2 := by
  simp only [reading,true_and]
  omega

theorem firstCross (n old chunk : Nat) :
    renewal «rabbi-yochanan-b-napacha» n old chunk ∧
      ¬ renewal «rabbi-yochanan-b-napacha» n old 0 ↔
    old < n ∧ n-old ≤ chunk := by
  simp only [renewal,true_and]
  omega

theorem sameRepair (n chunk : Nat) (pos : 0 < chunk) (small : chunk < n) :
    ¬ renewal «rabbi-yochanan-b-napacha» n 0 chunk ∧
    ¬ renewal «rabbi-yochanan-b-napacha» n (n-chunk) 0 ∧
    renewal «rabbi-yochanan-b-napacha» n (n-chunk) chunk := by
  simp only [renewal,true_and]
  omega

theorem noSnapshot (n : Nat) (h : 2 ≤ n) :
    ¬ ∃ test : Nat → Prop, ∀ old, old < n →
      (test 1 ↔ renewal «rabbi-yochanan-b-napacha» n old 1) := by
  rintro ⟨test,e⟩
  have a := e 0 (by omega)
  have b := e (n-1) (by omega)
  simp only [renewal,true_and] at a b
  have ha := a.mp (b.mpr (by omega))
  omega

end Talmud.SandalRenewal
