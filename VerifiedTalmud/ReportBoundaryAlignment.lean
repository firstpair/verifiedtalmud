import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 57a:6-7. Rav Pappa explains a possible alignment of the reports absent Rabbi Abbahu’s testimony of agreement.
MODEL: Test the counterfactual placing disagreement among the authorities at a shared endpoint only in the absence of that testimony.
-/
namespace Talmud.ReportBoundaryAlignment
open Catalog

def test (v w : Person) (t : Prop) (a b : Nat) := v=«rav-pappa» ∧ w=«rabbi-abahu» ∧ (¬t ∧ a=b)

def attribution6 : List String := ["אמר", "רב", "פפא", "אי", "לאו", "דאמר", "רבי", "אבהו", "לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "יוחנן", "דאנא", "ורבי", "יהושע", "בן", "לוי", "לא", "פלגינן", "אהדדי", "הוה", "אמינא", "רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי", "פליגי", "רב", "דימי", "ורבין", "לא", "פליגי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 11).take 3 = ["מיניה", "דרבי", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution6.drop 22).take 8 = ["הוה", "אמינא", "רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי"]) else
  if p = «rav-dimi» then decide ((attribution6.drop 31).take 2 = ["רב", "דימי"]) else
  if p = «ravin» then decide ((attribution6.drop 33).take 1 = ["ורבין"]) else
  false

theorem criterion (t : Prop) (a b : Nat) (h : test «rav-pappa» «rabbi-abahu» t a b) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rav-dimi» = true ∧
     participant «ravin» = true) ∧
    (¬test «rav-pappa» «rabbi-abahu» True b a ∧ (test «rav-pappa» «rabbi-abahu» t a (b+1) → False)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-abahu»] at * <;> grind

theorem boundary (t : Prop) (a b x y : Nat) (q : test «rav-pappa» «rabbi-abahu» t a b) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rav-dimi» = true ∧
     participant «ravin» = true) ∧
    (test «rav-pappa» «rabbi-abahu» t (a+x) (b+y) ↔ x=y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rabbi-abahu»] at * <;> grind

end Talmud.ReportBoundaryAlignment
