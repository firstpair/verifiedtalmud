import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 98b:2. Rav states a nine-month prerequisite for the coming of the son of David.
MODEL: Use elapsed whole months since the beginning of the stated period. Treat this as a necessary condition, with no calendar prediction.
-/
namespace Talmud.NineMonthPrecondition
open Catalog

def test (v : Person) (c : Prop) (s t : Nat) := v=«rav» ∧ ((c → s+9≤t))

def attribution2 : List String := ["אמר", "רב", "אין", "בן", "דוד", "בא", "עד", "שתתפשט", "המלכות", "על", "ישראל", "תשעה", "חדשים", "שנאמר", "(מיכה", "ה,", "ב)", "לכן", "יתנם", "עד", "עת", "יולדה", "ילדה", "ויתר", "אחיו", "ישובון", "על", "בני", "ישראל"]

def participant (p : Person) : Bool :=
  if p = «micah» then decide ((attribution2.drop 14).take 3 = ["(מיכה", "ה,", "ב)"]) else
  false

theorem criterion (s t d : Nat) (h : s≤t) :
    (participant «micah» = true) ∧
    (test «rav» True s (t+d) ↔ 9-(t-s)≤d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s t : Nat) :
    (participant «micah» = true) ∧
    ((test «rav» True s t ∧ test «rav» False s t) ↔ 9≤t-s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.NineMonthPrecondition
