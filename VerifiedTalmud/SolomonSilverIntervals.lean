import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 21b:14. The reconciliation assigns the two reports on silver to opposite sides of Solomon’s marriage.
MODEL: Use ordered times for the earlier report, marriage and later report. Follow the supplied English ordering without imputing a monetary value to stones. Record strict precedence in discrete slots.
-/
namespace Talmud.SolomonSilverIntervals
open Catalog

def test (v : Person) (a b m : Nat) := v=«king-solomon» ∧ (a<m ∧ m<b)

def attribution14 : List String := ["(רבי)", "יצחק", "רמי", "כתיב", "(דברי", "הימים", "ב", "ט,", "כ)", "אין", "כסף", "נחשב", "בימי", "שלמה", "למאומה", "וכתיב", "(מלכים", "א", "י,", "כז)", "ויתן)", "שלמה", "את", "הכסף", "בירושלים", "כאבנים", "לא", "קשיא", "כאן", "קודם", "שנשא", "שלמה", "את", "בת", "פרעה", "כאן", "לאחר", "שנשא", "שלמה", "את", "בת", "פרעה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution14.drop 0).take 2 = ["(רבי)", "יצחק"]) else
  if p = «pharaohs-daughter-wife-of-solomon» then decide ((attribution14.drop 29).take 6 = ["קודם", "שנשא", "שלמה", "את", "בת", "פרעה"]) else
  false

theorem criterion (a b : Nat) :
    (participant «rabbi-yitzhak» = true ∧
     participant «pharaohs-daughter-wife-of-solomon» = true) ∧
    ((∃ m : Nat, test «king-solomon» a b m) ↔ a+2≤b) := by
  refine ⟨by decide, ?_⟩
  simp [test] <;> constructor
  · rintro ⟨m,h⟩
    omega
  · intro h
    exact ⟨a+1,by omega⟩

theorem boundary (a b m n : Nat) (h : test «king-solomon» a b m) (q : test «king-solomon» a b n) :
    (participant «rabbi-yitzhak» = true ∧
     participant «pharaohs-daughter-wife-of-solomon» = true) ∧
    ((m≠n → 3≤b-a) ∧ (b-a=2 → m=n)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SolomonSilverIntervals
