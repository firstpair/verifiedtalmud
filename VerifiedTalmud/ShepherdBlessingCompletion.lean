import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40b:6-9. Rav credits Binyamin the shepherd with the first blessing after the divine name is supplied.
MODEL: Fix the cited Aramaic formula and count the other distinct blessings recited among the required three. Do not credit the first when the name is omitted.
-/
namespace Talmud.ShepherdBlessingCompletion
open Catalog

def test (v : Person) (n : Prop) (r : Nat) := v=«rav» ∧ (r≤2 ∧ (n ∧ 3≤r+1 ∨ ¬n ∧ 3≤r))

def attribution6 : List String := ["בנימין", "רעיא", "כרך", "ריפתא", "ואמר", "בריך", "מריה", "דהאי", "פיתא", "אמר", "רב", "יצא", "והאמר", "רב", "כל", "ברכה", "שאין", "בה", "הזכרת", "השם", "אינה", "ברכה", "דאמר", "בריך", "רחמנא", "מריה", "דהאי", "פיתא"]

def participant (p : Person) : Bool :=
  if p = «binyamin-the-shepherd» then decide ((attribution6.drop 0).take 2 = ["בנימין", "רעיא"]) else
  false

theorem criterion (n : Prop) (r : Nat) :
    (participant «binyamin-the-shepherd» = true) ∧
    (test «rav» n r ↔ n ∧ r=2) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n : Prop) (r : Nat) (h : r≤2) :
    (participant «binyamin-the-shepherd» = true) ∧
    (test «rav» n (r+(2-r)) ∧ (∀ k : Nat, k<2-r → ¬test «rav» n (r+k)) ↔ n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ShepherdBlessingCompletion
