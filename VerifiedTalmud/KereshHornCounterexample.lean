import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 59b:8. Rav Yehuda identifies the permitted one-horned keresh with the gazelle of Bei Ilaei.
MODEL: Test candidate necessary lower bounds on horn count for permission against this example only. The example does not prove sufficiency of any bound.
-/
namespace Talmud.KereshHornCounterexample
open Catalog

def test (v : Person) (n : Nat) := v=«rav-yehudah-b-yechezkel» ∧ ((1≥n))

def attribution8 : List String := ["וקרש", "אע\"פ", "שאין", "לו", "אלא", "קרן", "אחת", "מותר:", "אמר", "רב", "יהודה", "קרש", "טביא", "דבי", "עילאי", "טגרס", "אריא", "דבי", "עילאי", "אמר", "רב", "כהנא", "תשע", "אמהתא", "הוי", "בין", "אונא", "לאונא", "דאריא", "דבי", "עילאי", "אמר", "רב", "יוסף", "שיתסר", "אמהתא", "הוי", "משכיה", "דטביא", "דבי", "עילאי"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution8.drop 20).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((attribution8.drop 32).take 2 = ["רב", "יוסף"]) else
  false

theorem criterion (n m : Nat) (q : test «rav-yehudah-b-yechezkel» n) (h : m>0) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (test «rav-yehudah-b-yechezkel» (n+m) ↔ n=0 ∧ m=1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n m : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rav-yosef-b-chiyya» = true) ∧
    (test «rav-yehudah-b-yechezkel» n ∧ test «rav-yehudah-b-yechezkel» m ∧ ¬test «rav-yehudah-b-yechezkel» (n+m) ↔ n=1 ∧ m=1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.KereshHornCounterexample
