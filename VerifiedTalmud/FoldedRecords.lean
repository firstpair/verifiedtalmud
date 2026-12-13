import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:1:1–4,9–10.
MODEL: Compare the signature and number requirements only. Assume all
other clauses permit conversion to a simple instrument. In the erasure
case use the Greek tens identified in Guggenheimer notes 36–37.
-/

namespace Talmud.FoldedRecords
open Catalog

def standard (folded inside : Bool) (n : Nat) : Prop :=
  if folded then inside = false ∧ 3 ≤ n else inside = true ∧ 2 ≤ n

def repair (teacher : Person) (folded inside : Bool) (n : Nat) : Prop :=
  standard folded inside n ∨
    teacher = «rabbi-hananiah-b-gamaliel» ∧ folded = true ∧ standard false inside n

theorem conversionCases (f i : Bool) (n : Nat) :
    (repair «rabbi-hananiah-b-gamaliel» f i n ∧ ¬ standard f i n) ↔
      f = true ∧ i = true ∧ 2 ≤ n := by
  cases f <;> cases i <;> simp [repair,standard]

theorem eitherFace (n : Nat) :
    (∀ i, repair «rabbi-hananiah-b-gamaliel» true i n) ↔ n ≥ 3 := by
  simp [repair,standard]
  omega

theorem minimumDifference (n : Nat) :
    (repair «rabbi-hananiah-b-gamaliel» true true n ∧
      ¬ repair «rabbi-hananiah-b-gamaliel» true false n) ↔ n = 2 := by
  simp [repair,standard]
  omega

/-- Only the portion ending in -konta survives as uncontested text. -/
def compatible (judge investigator : Person) (amount : Nat) : Prop :=
  judge = «rebbi-huna» ∧ investigator = «rebbi-shammai» ∧
    ∃ k : Nat, 3 ≤ k ∧ k ≤ 9 ∧ amount = 10*k

theorem guaranteedAmount (safe : Nat) :
    (∀ n, compatible «rebbi-huna» «rebbi-shammai» n → safe ≤ n) ↔ safe ≤ 30 := by
  constructor
  · intro h
    exact h 30 ⟨rfl,rfl,3,by decide,by decide,rfl⟩
  · rintro h n ⟨_,_,k,_,_,_⟩
    omega

theorem ambiguousOriginal :
    compatible «rebbi-huna» «rebbi-shammai» 50 ∧
    compatible «rebbi-huna» «rebbi-shammai» 80 := by
  exact ⟨⟨rfl,rfl,5,by decide,by decide,rfl⟩,⟨rfl,rfl,8,by decide,by decide,rfl⟩⟩

theorem reconstruction (n : Nat) :
    (compatible «rebbi-huna» «rebbi-shammai» n ∧ 80-n = 30 ∧ n-30 = 20) ↔
    n = 50 := by
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · rintro rfl
    exact ⟨ambiguousOriginal.1,rfl,rfl⟩

theorem fixedGap (n : Nat) (hn : compatible «rebbi-huna» «rebbi-shammai» n)
    (h : n ≤ 80) : (80-n)+(n-30) = 50 := by
  have := (guaranteedAmount 30).mpr (Nat.le_refl _) n hn
  omega

end Talmud.FoldedRecords
