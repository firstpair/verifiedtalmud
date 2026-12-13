import VerifiedTalmud.Catalog

namespace Talmud.HeapCondition
open Catalog

/- SOURCE: Nazir 8a:7–10.
MODELING: Encode the possible quantities in the lost heap as an inclusive nonempty interval. The threshold is one hundred kor. Distinguish uncertain entry from uncertain duration. Use the stated strict and lenient treatments only for the entry question. -/

def bound (p : Person) (low high : Nat) :=
  (p = «shimon-bar-yochai» ∧ 100 ≤ high) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ 100 ≤ low)

theorem strict (a b : Nat) (h : a ≤ b) :
    bound «shimon-bar-yochai» a b ↔ ∃ n, a ≤ n ∧ n ≤ b ∧ 100 ≤ n := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [bound,ne]
  constructor
  · exact fun x => ⟨b,h,Nat.le_refl _,x⟩
  · rintro ⟨n,_,_,_⟩
    omega

theorem lenient (a b : Nat) (h : a ≤ b) :
    bound «rabbi-yehudah-b-ilai» a b ↔ ∀ n, a ≤ n → n ≤ b → 100 ≤ n := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  simp [bound,ne]
  constructor
  · exact fun x _ y _ => Nat.le_trans x y
  · exact fun f => f a (Nat.le_refl _) h

theorem separates (a b : Nat) :
    (bound «shimon-bar-yochai» a b ∧ ¬ bound «rabbi-yehudah-b-ilai» a b) ↔
      a < 100 ∧ 100 ≤ b := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  simp [bound,ne,Ne.symm ne]
  <;> omega

def remains (p : Person) (entered ended : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ entered ∧ ¬ ended

theorem separatesQuestions :
    remains «rabbi-yochanan-b-napacha» True False ∧
      ¬ bound «rabbi-yehudah-b-ilai» 99 100 ∧ bound «shimon-bar-yochai» 99 100 := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  simp [remains,bound,ne]

end Talmud.HeapCondition
