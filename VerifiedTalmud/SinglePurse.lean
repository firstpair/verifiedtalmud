import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 14b:9. Jeremiah questions three people with pooled resources. The household analogy is challenged by reference to Rav Pappa and the daughter of Abba of Sura.
MODEL: Compare counting persons with counting distinct financial units in the two limiting cases.
-/
namespace Talmud.SinglePurse
open Catalog

def enough (judge : Person) (separateNeeded : Bool) (units : Nat) :=
  judge = «rabbi-yirmeyah» ∧ (separateNeeded = true → 3 ≤ units)

def possible (husband father : Person) (units : Nat) :=
  husband = «rav-pappa» ∧ father = «abba-sura» ∧ units=3

theorem familyCase (n : Nat) (h : possible «rav-pappa» «abba-sura» n) :
    ∀ b, enough «rabbi-yirmeyah» b n := by
  simp [enough,h.2.2]

theorem test (n : Nat) :
    (enough «rabbi-yirmeyah» false n ∧ ¬ enough «rabbi-yirmeyah» true n) ↔ n < 3 := by
  simp [enough]

theorem notSettled :
    ¬ ∀ b, (∀ n, possible «rav-pappa» «abba-sura» n → enough «rabbi-yirmeyah» b n) →
      enough «rabbi-yirmeyah» b 1 := by
  intro h
  have e := h true (fun n p => familyCase n p true)
  simp [enough] at e

end Talmud.SinglePurse
