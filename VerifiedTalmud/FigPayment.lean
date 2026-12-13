import VerifiedTalmud.Catalog

namespace Talmud.FigPayment
open Catalog

/- SOURCE: Jerusalem Maasrot 2:3:1,6,8. Buying five figs for an issar.
MODELING: A batch is a number held together. Zero-size steps are
irrelevant. The contrast is about the need to tithe before eating,
not about tax rates. Keep the later challenge to the garden inference. -/

def together (batches : List Nat) := ∃ n ∈ batches, 2 ≤ n

def requires (p : Person) (delivered : Prop) (xs : List Nat) :=
  together xs ∨ (p = «rabbi-meir» ∧ delivered)

theorem split (d : Prop) (xs : List Nat) :
    (requires «rabbi-meir» d xs ∧ ¬ requires «rabbi-yehudah-b-ilai» d xs) ↔
      d ∧ ∀ n ∈ xs, n ≤ 1 := by
  simp [requires,together,«rabbi-meir»,«rabbi-yehudah-b-ilai»]
  grind

theorem distributed (xs ys : List Nat) :
    requires «rabbi-yehudah-b-ilai» True (xs ++ ys) ↔
    requires «rabbi-yehudah-b-ilai» True xs ∨ requires «rabbi-yehudah-b-ilai» True ys := by
  simp [requires,together,List.mem_append]
  grind

theorem fiveInsufficient :
    ∃ xs ys : List Nat, xs.sum = 5 ∧ ys.sum = 5 ∧
      requires «rabbi-yehudah-b-ilai» True xs ∧ ¬ requires «rabbi-yehudah-b-ilai» True ys := by
  refine ⟨[2,1,1,1],[1,1,1,1,1],?_⟩
  simp [requires,together,«rabbi-yehudah-b-ilai»,«rabbi-meir»]

def ownPicking (via teacher : Person) (xs : List Nat) :=
  via = «rav-zera» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ together xs

theorem ownFood (xs : List Nat) (p : Person) :
    requires p False xs ↔ ownPicking «rav-zera» «rabbi-yochanan-b-napacha» xs := by
  simp [requires,ownPicking]

theorem nameAlone (xs : List Nat) (single : ¬ together xs) :
    ¬ ∃ rule : Prop → Prop, ∀ (roses : Prop), (rule True ↔ requires «rabbi-meir» roses xs) := by
  rintro ⟨rule,h⟩
  have a := (h True).mpr (.inr ⟨rfl,trivial⟩)
  exact ((h False).mp a).elim single (fun k => k.2)

end Talmud.FigPayment
