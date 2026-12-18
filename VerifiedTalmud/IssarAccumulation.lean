import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 45a:5. Joshua ben Levi combines separate areas of loss toward the issar measure.
MODEL: Use common integral area units and disjoint contributions. Exclude the separate majority test for cases without loss.
-/
namespace Talmud.IssarAccumulation
open Catalog

def test (v : Person) (measure first second : Nat) := v=«rabbi-yehoshua-b-levi» ∧ measure≤first+second

def attribution5 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יהושע", "בן", "לוי", "ניטלה", "הימנה", "רצועה", "מצטרפת", "לכאיסר", "בעא", "מיניה", "רבי", "יצחק", "בר", "נחמני", "מרבי", "יהושע", "בן", "לוי", "ניקבה", "כנפה", "מהו", "אמר", "ליה", "הרי", "אמרו", "נקבים", "שיש", "בהן", "חסרון", "מצטרפין", "לכאיסר", "ושאין", "בהן", "חסרון", "מצטרפין", "לרובא"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution5.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yitzhak-b-nahmani» then decide ((attribution5.drop 16).take 4 = ["רבי", "יצחק", "בר", "נחמני"]) else
  false

theorem criterion (m a b : Nat) (_h : a<m) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-b-nahmani» = true) ∧
    (test «rabbi-yehoshua-b-levi» m a b ↔ m-a≤b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (m a b : Nat) (_h : test «rabbi-yehoshua-b-levi» m a b) (_k : ¬test «rabbi-yehoshua-b-levi» m a 0) (_l : ¬test «rabbi-yehoshua-b-levi» m 0 b) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-b-nahmani» = true) ∧
    (0<a ∧ 0<b ∧ a+b<2*m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.IssarAccumulation
