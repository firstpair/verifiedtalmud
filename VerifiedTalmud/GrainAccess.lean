import VerifiedTalmud.Catalog
/-! Bava Batra 91a:7 and 91b:4. MODEL: for positive quantities,
compare seahs per sela by cross multiplication. Money scarcity is
a separate override in the reported case. The qualification by ability
to buy in 91a is treated separately. No practical ruling. -/
namespace Talmud.GrainAccess
open Catalog

def price (grain money : Nat) := grain ≤ 2*money

def signal (via p : Person) (scarce : Bool) (g m : Nat) :=
  via = «rabbah-bar-bar-chanah» ∧ p = «rabbi-yochanan-b-napacha» ∧ (scarce = true ∨ price g m)

theorem sharp (g m : Nat) :
    (signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» true g m ∧ ¬ signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false g m) ↔ 2*m < g := by
  simp [signal,price]

theorem four (m : Nat) (h : m>0) :
    signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» true (4*m) m ∧ ¬ signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false (4*m) m :=
  (sharp _ _).mpr (by omega)

theorem threshold (n : Nat) :
    signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false (2*n) n ∧ ¬ signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» false (2*n+1) n := by
  simp [signal,price]

theorem pooled (g m a b : Nat) (s : Bool)
    (h : signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» s g m) (j : signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» s a b) :
    signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» s (g+a) (m+b) := by
  cases s <;> simp [signal,price] at *
  omega

theorem neutral (g m b : Nat) (s : Bool) :
    signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» s (g+2*b) (m+b) ↔ signal «rabbah-bar-bar-chanah» «rabbi-yochanan-b-napacha» s g m := by
  cases s <;> simp [signal,price]
  omega

def veto (p : Person) (canBuy : Bool) := p = «shimon-bar-yochai» ∧ canBuy = true

theorem one (n : Nat) (h : n > 0) :
    price n n ∧ veto «shimon-bar-yochai» true ∧ ¬ price (4*n) n := by
  simp [price,veto]
  omega

end Talmud.GrainAccess
