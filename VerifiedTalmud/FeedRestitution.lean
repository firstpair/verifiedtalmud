import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:9. The Sages agree with Meir on the monetary component, six kav for a cow and four for a donkey.
MODEL: independent compensable cases added in whole kav. Isolate payment without modeling penalties.
-/
namespace Talmud.FeedRestitution
open Catalog

def amount (v : Person) (cows donkeys kav : Nat) :=
  v = «rabbi-meir» ∧ kav=6*cows+4*donkeys

theorem range (heads total : Nat) :
    (∃ c d, c+d=heads ∧ amount «rabbi-meir» c d total) ↔
      4*heads ≤ total ∧ total ≤ 6*heads ∧ total%2=0 := by
  simp [amount]
  constructor
  · rintro ⟨c,d,_,_⟩
    omega
  · intro h
    exact ⟨(total-4*heads)/2, (6*heads-total)/2, by omega⟩

theorem identify (a b c d t : Nat)
    (h : amount «rabbi-meir» a b t) (k : amount «rabbi-meir» c d t) :
    (a+b=c+d ↔ a=c ∧ b=d) ∧ (a<c ↔ c+d<a+b) := by
  unfold amount at *
  omega

theorem exchange (a b t : Nat) :
    amount «rabbi-meir» (a+2) b t ↔ amount «rabbi-meir» a (b+3) t := by
  simp [amount]
  omega

end Talmud.FeedRestitution
