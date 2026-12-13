import VerifiedTalmud.Catalog
/-! Bava Batra 91a:4. DISPUTE: Mari bar Mari reports Rav and
Shmuel without matching either to a view. MODEL: positive cost,
prohibit a doubled price or higher, versus a second merchant.
Prices in a common integral unit. No commercial guidance. -/
namespace Talmud.EggResale
open Catalog

def rejects (via authority : Person) (ravPrice nextMerchant : Bool) (cost ask : Nat) :=
  via = «mari-bar-mari» ∧ (authority=«rav» ∨ authority=«shmuel-(amora)») ∧
   (if (authority=«rav») = (ravPrice=true) then 2*cost≤ask else nextMerchant=true)

theorem symmetry (r m : Bool) (c a : Nat) :
    rejects «mari-bar-mari» «rav» r m c a ↔ rejects «mari-bar-mari» «shmuel-(amora)» (!r) m c a := by
  cases r <;> simp +decide [rejects]

theorem joint (r m : Bool) (c a : Nat) :
    (rejects «mari-bar-mari» «rav» r m c a ∧ rejects «mari-bar-mari» «shmuel-(amora)» r m c a) ↔
    2*c≤a ∧ m=true := by
  cases r <;> simp +decide [rejects,and_comm]

theorem either (r m : Bool) (c a : Nat) :
    (rejects «mari-bar-mari» «rav» r m c a ∨ rejects «mari-bar-mari» «shmuel-(amora)» r m c a) ↔
    2*c≤a ∨ m=true := by
  cases r <;> simp +decide [rejects,or_comm]

theorem boundary (c : Nat) (h : c>0) (r : Bool) :
    ¬ (rejects «mari-bar-mari» «rav» r false c (2*c-1) ∨ rejects «mari-bar-mari» «shmuel-(amora)» r false c (2*c-1)) ∧
    (rejects «mari-bar-mari» «rav» r false c (2*c) ∨ rejects «mari-bar-mari» «shmuel-(amora)» r false c (2*c)) := by
  rw [either,either]; simp; omega

theorem separate (c : Nat) (h : c>0) (r : Bool) :
    (rejects «mari-bar-mari» «rav» r true c c ↔ ¬ rejects «mari-bar-mari» «rav» r false c (2*c)) ∧
    (rejects «mari-bar-mari» «shmuel-(amora)» r true c c ↔ ¬ rejects «mari-bar-mari» «shmuel-(amora)» r false c (2*c)) := by
  cases r <;> simp +decide [rejects] <;> omega

theorem identify (c : Nat) (r : Bool) :
    rejects «mari-bar-mari» «rav» r false c (2*c) ↔ r=true := by
  cases r <;> simp [rejects]

end Talmud.EggResale
