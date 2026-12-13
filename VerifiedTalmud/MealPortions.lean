import VerifiedTalmud.Catalog

namespace Talmud.MealPortions
open Catalog

/- SOURCE: Jerusalem Peah 8:4:1,4. Minimum gifts in kind, Abba
Shaul's resale test for other produce, and Isaac Atoshiyya's report
from the school of Yannai about raw peas for an eruv.
MODELING: Wine and oil amounts in eighths of a log. Aggregate for
identical separate allocations without substituting commodities.
Prices below are integral and fixed for the hypothetical sale. -/

inductive Liquid where | wine | oil
def baseline : Liquid → Nat
  | .wine => 4
  | .oil => 2

def reduced (p : Person) (q : Liquid) (n units : Nat) :=
  p = Person.akiva ∧ n * (baseline q / 2) ≤ units

theorem doubleCapacity (q : Liquid) (n stock : Nat) :
    reduced Person.akiva q (2*n) stock ↔ n * baseline q ≤ stock := by
  cases q <;> simp [reduced,baseline] <;> omega

theorem changeRange (q : Liquid) (n stock : Nat) :
    (reduced Person.akiva q n stock ∧ ¬ n * baseline q ≤ stock) ↔
      n * baseline q ≤ 2*stock ∧ stock < n * baseline q := by
  cases q <;> simp [reduced,baseline] <;> omega

theorem bothLiquids (n wine oil : Nat) :
    (reduced Person.akiva .wine n wine ∧ reduced Person.akiva .oil n oil) ↔
      n ≤ min (wine / 2) oil := by
  simp [reduced,baseline]
  omega

def proceeds (teacher : Person) (sale oneMeal : Nat) :=
  teacher = «abba-shaul» ∧ 2 * oneMeal ≤ sale

theorem shortfall (sale price extra : Nat) :
    proceeds «abba-shaul» (sale + extra) price ↔ 2*price - sale ≤ extra := by
  simp only [proceeds,eq_self,true_and]
  omega

-- One portion is the amount used with a single meal. The source
-- fixes two meals without converting raw peas into monetary value.
def peas (via hearer : Person) (amount portion : Nat) :=
  via = «rebbi-isaac-atoshiyya» ∧ hearer = «rav-zera» ∧ 2*portion ≤ amount

theorem distinctTests (portion price : Nat) (p : 0 < portion) (q : 0 < price) :
    (∃ amount sale, peas «rebbi-isaac-atoshiyya» «rav-zera» amount portion ∧
      ¬ proceeds «abba-shaul» sale price) ∧
    (∃ amount sale, proceeds «abba-shaul» sale price ∧
      ¬ peas «rebbi-isaac-atoshiyya» «rav-zera» amount portion) := by
  refine ⟨⟨2*portion,0,?_⟩,⟨0,2*price,?_⟩⟩ <;>
    simp only [peas,proceeds,eq_self,true_and] <;> omega

theorem priceBridge (amount portion cost : Nat) (positive : 0 < cost) :
    peas «rebbi-isaac-atoshiyya» «rav-zera» amount portion ↔
      proceeds «abba-shaul» (amount * cost) (portion * cost) := by
  simp only [peas,proceeds,eq_self,true_and,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right_iff positive).symm

end Talmud.MealPortions
