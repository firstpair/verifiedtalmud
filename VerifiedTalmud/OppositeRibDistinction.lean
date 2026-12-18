import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52a:11-12. The reply on Rav’s behalf distinguishes opposing ribs from the majority-on-one-side test.
MODEL: For equal-sized rows count disjoint positions, with no corresponding pair in the majority case. Contrast an aligned pair with similarly sized nonaligned samples by recording whether the two sets overlap. Use only the disjoint implication.
-/
namespace Talmud.OppositeRibDistinction
open Catalog

def test (v : Person) (n a b : Nat) := v=«rav» ∧ (a+b≤n)

def attribution11 : List String := ["מכלל", "דרב", "כהנא", "ורב", "אסי", "צלע", "בלא", "חוליא", "אמרי", "ואמר", "להו", "גיסטרא", "קאמריתו", "והאמר", "עולא", "בן", "זכאי", "אמר", "נעקרו", "ברוב", "צד", "אחד", "נשתברו", "ברוב", "שני", "צדדין"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution11.drop 3).take 3 = ["ורב", "אסי", "צלע"]) else
  if p = «ulla» then decide ((attribution11.drop 13).take 4 = ["והאמר", "עולא", "בן", "זכאי"]) else
  false

theorem criterion (n a b : Nat) (h : test «rav» n a b) (q : n<2*a) :
    (participant «rav-assi» = true ∧
     participant «ulla» = true) ∧
    (2*b<n ∧ b<a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n a b : Nat) (h : n≤2*a) (q : n<2*b) :
    (participant «rav-assi» = true ∧
     participant «ulla» = true) ∧
    (¬test «rav» n a b ∧ 0<a+b-n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.OppositeRibDistinction
