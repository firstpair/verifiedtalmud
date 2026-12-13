import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:6:1,3,5.
MODEL: Separate a price ceiling from eligibility of the seller.
Model only the two seller descriptions in the argument about Sidon.
The unresolved third legal form in 4:6:3 is kept independent.
-/

namespace Talmud.SidonPurchases
open Catalog

def fits (reporter : Person) (exceptional : Bool) (value price : Nat) :=
  reporter = «rebbi-samuel-b-natan» ∧ exceptional = true ∧ price ≤ value

theorem priceInsufficient (p v : Nat) (h : p ≤ v) :
    fits «rebbi-samuel-b-natan» true v p ∧ ¬ fits «rebbi-samuel-b-natan» false v p := by
  simp [fits,h]

theorem adjustment (p v k : Nat) (e : Bool) :
    fits «rebbi-samuel-b-natan» e v (p-k) ↔ e = true ∧ p-v ≤ k := by
  simp [fits]
  omega

theorem separateSales (a b x y : Nat)
    (h : fits «rebbi-samuel-b-natan» true a x) (k : fits «rebbi-samuel-b-natan» true b y) :
    fits «rebbi-samuel-b-natan» true (a+b) (x+y) := by
  simp [fits] at *
  omega

theorem bundleFails (n : Nat) (h : 1 < n) :
    fits «rebbi-samuel-b-natan» true (n+n) ((n+1)+(n-1)) ∧
    ¬ fits «rebbi-samuel-b-natan» true n (n+1) ∧ 0 < n-1 := by
  simp [fits]
  omega

inductive Form | sale | loan | cession
def resolution (judge asker : Person) (openCase : Bool) (f : Form) :=
  judge = «rabbi-ammi» ∧ asker = «rebbi-isaac-the-goldsmith» ∧
    (f = .loan ∨ (f = .cession ∧ openCase = true))

theorem undecided (f : Form) :
    (resolution «rabbi-ammi» «rebbi-isaac-the-goldsmith» true f ∧
    ¬ resolution «rabbi-ammi» «rebbi-isaac-the-goldsmith» false f) ↔ f = .cession := by
  cases f <;> simp [resolution]

end Talmud.SidonPurchases
