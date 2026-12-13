import VerifiedTalmud.Catalog
/-! 21a:11. Rav Huna tests whether any individual loaf could be given to a child without objection. Adding one loaf preserves the test exactly when the original batch passes and the added loaf can also be given. If at least two loaves are under consideration, one loaf could be available to the child while the condition on every loaf still fails. The distinction is between a choice of any loaf and a single fixed allowance. -/
namespace Talmud.HunaAndEachLoafInTheBatch
open Catalog

def words : List String := ["בעו", "מניה", "מרב", "הונא", "הני", "בני", "באגא", "דרמו", "עלייהו", "קמחא", "דבני", "חילא", "מהו", "לאפותה", "בי\"ט", "אמר", "(ליה)", "חזינא", "אי", "יהבי", "ליה", "רפתא", "לינוקא", "ולא", "קפדי", "כל", "חדא", "וחדא", "חזיא", "לינוקא", "ושרי", "ואי", "לאו", "אסור"]

def allAvailable (n : Nat) (mayGive : Nat → Prop) := ∀ i, i < n → mayGive i

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["מרב", "הונא"]) else
  false

theorem textualCase (n : Nat) (f : Nat → Prop) :
    (inPassage «rav-huna» = true ∧
     (words.drop 18).take 7 = ["אי", "יהבי", "ליה", "רפתא", "לינוקא", "ולא", "קפדי"] ∧
     (words.drop 25).take 6 = ["כל", "חדא", "וחדא", "חזיא", "לינוקא", "ושרי"]) ∧
    (allAvailable (n+1) f ↔ allAvailable n f ∧ f n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
  · rintro ⟨h,k⟩ i hi; by_cases e : i = n
    · exact e.symm ▸ k
    · exact h i (by omega)

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 25).take 9 = ["כל", "חדא", "וחדא", "חזיא", "לינוקא", "ושרי", "ואי", "לאו", "אסור"]) ∧
    (2 ≤ n → ∃ f, f 0 ∧ ¬ allAvailable n f) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨fun i => i = 0,rfl,fun a => Nat.one_ne_zero (a 1 (by omega))⟩

end Talmud.HunaAndEachLoafInTheBatch
