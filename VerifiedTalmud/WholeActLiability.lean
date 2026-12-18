import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 72a:5-6. Rav Ashi objects that full liability requires the whole act to concern the owner’s property.
MODEL: Represent the initial qualifying part and subsequent disqualified part by additive lengths. The rival suggestion uses just the first positive portion.
-/
namespace Talmud.WholeActLiability
open Catalog

def test (v : Person) (p q : Nat) := v=«rav-ashi» ∧ (0<p ∧ p=p+q)

def attribution6 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרבא", "כי", "קא", "מחייב", "אההוא", "פורתא", "א\"ל", "רב", "אשי", "לא", "תידחי", "וטבחו", "כולו", "בעינן", "וליכא"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-son-of-rava» then decide ((attribution6.drop 1).take 4 = ["רב", "הונא", "בריה", "דרבא"]) else
  if p = «rava» then decide ((attribution6.drop 4).take 1 = ["דרבא"]) else
  false

theorem criterion (p q : Nat) :
    (participant «rav-huna-son-of-rava» = true ∧
     participant «rava» = true) ∧
    (0<p ∧ ¬test «rav-ashi» p q ↔ 0<p ∧ 0<q) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p q r : Nat) (h : 0<p) (k : r≤q) :
    (participant «rav-huna-son-of-rava» = true ∧
     participant «rava» = true) ∧
    (test «rav-ashi» (p+r) (q-r) ↔ r=q) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.WholeActLiability
