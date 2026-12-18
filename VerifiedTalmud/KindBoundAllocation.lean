import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 53b:17. Rabbi Ami transmits separate requirements for different kinds with alternative attributions.
MODEL: Model two distinct kinds with independent quotas. Consider whether meeting the total amount permits shortage in either kind when cross-allocation is invalid.
-/
namespace Talmud.KindBoundAllocation
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabbi-ammi» ∧ (a≤x ∧ b≤y)

def attribution17 : List String := ["תנן", "התם", "אין", "תורמין", "ממין", "על", "שאינו", "מינו", "ואם", "תרם", "אין", "תרומתו", "תרומה", "מנא", "הני", "מילי", "אמר", "רבי", "אמי", "אמר", "רבי", "ינאי", "ואמרי", "לה", "א\"ר", "אמי", "אמר", "רבי", "שמעון", "בן", "לקיש", "(במדבר", "יח,", "יב)", "כל", "חלב", "יצהר", "וכל", "חלב", "תירוש", "ודגן", "אמרה", "תורה", "תן", "חלב", "לזה", "וחלב", "לזה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((attribution17.drop 19).take 3 = ["אמר", "רבי", "ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution17.drop 26).take 5 = ["אמר", "רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem criterion (a b x y : Nat) (h : a+b=x+y) :
    (participant «rabbi-yannai» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rabbi-ammi» a b x y ↔ a=x ∧ b=y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b x y k : Nat) (h : test «rabbi-ammi» a b x y) :
    (participant «rabbi-yannai» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rabbi-ammi» a b (x+k) (y-k) ↔ k≤y-b ∨ b=0) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.KindBoundAllocation
