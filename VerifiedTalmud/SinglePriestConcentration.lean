import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 63a:23. Abba bar Zavda criticizes concentrating all gifts on one priest.
MODEL: Use two possible recipients and nonempty integral allocations. Model only concentration, without a causal prediction.
-/
namespace Talmud.SinglePriestConcentration
open Catalog

def test (v : Person) (first second : Nat) := v=«rebbi-abba-b-zavida» ∧ 0<first+second ∧ (first=0 ∨ second=0)

def attribution23 : List String := ["אמר", "רבי", "אבא", "בר", "זבדא", "כל", "הנותן", "מתנותיו", "לכהן", "אחד", "מביא", "רעב", "לעולם", "שנאמר", "(שמואל", "ב", "כ,", "כו)", "עירא", "היאירי", "היה", "כהן", "לדוד", "לדוד", "הוא", "דהוה", "כהן", "לכו\"ע", "לא", "אלא", "שהיה", "משגר", "לו", "מתנותיו", "וכתיב", "בתריה", "ויהי", "רעב", "בימי", "דוד"]

def participant (p : Person) : Bool :=
  if p = «ira-the-jairite» then decide ((attribution23.drop 18).take 2 = ["עירא", "היאירי"]) else
  if p = «king-david» then decide ((attribution23.drop 38).take 2 = ["בימי", "דוד"]) else
  false

theorem criterion (a b : Nat) (_h : 0<a+b) :
    (participant «ira-the-jairite» = true ∧
     participant «king-david» = true) ∧
    (¬test «rebbi-abba-b-zavida» a b ↔ 0<a ∧ 0<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a k : Nat) (_h : k≤a) (_m : 0<a) :
    (participant «ira-the-jairite» = true ∧
     participant «king-david» = true) ∧
    (¬test «rebbi-abba-b-zavida» (a-k) k ↔ 0<k ∧ k<a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SinglePriestConcentration
