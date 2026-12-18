import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CourtFinality

/-!
SOURCE: Shevuot 32a:13-14. Abaye answers Rav Pappa’s proposed court-only oath requirement by invoking the repeated liability text.
MODEL: Assume repeated identical oaths and denial in court. The court-only hypothesis cannot use an outside oath and an inside series yields at most one.
-/
namespace Talmud.OathLocationInference
open Catalog

def test (v : Person) (outside : Bool) (n : Nat) := if outside then (if v=«abaye» then n else 0) else min n 1

def attribution13 : List String := ["א\"ל", "רב", "פפא", "לאביי", "אי", "הכי", "אימא", "שבועה", "גופא", "בב\"ד", "אין", "ושלא", "בבית", "דין", "לא"]
def attribution14 : List String := ["לא", "ס\"ד", "דתניא", "(ויקרא", "ה,", "ה)", "לאחת", "לחייב", "על", "כל", "אחת", "ואחת", "ואי", "ס\"ד", "בב\"ד", "מי", "מחייב", "על", "כל", "אחת", "ואחת", "והתנן", "השביע", "עליהן", "חמשה", "פעמים", "בפני", "ב\"ד", "וכפרו", "אין", "חייבין", "אלא", "אחת", "אמר", "ר'", "שמעון", "מה", "טעם", "הואיל", "ואינם", "יכולין", "לחזור", "ולהודות", "אלא", "לאו", "שמע", "מינה", "שבועה", "חוץ", "לב\"ד", "כפירה", "בב\"ד:"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution13.drop 0).take 3 = ["א\"ל", "רב", "פפא"]) else
  if p = «shimon-bar-yochai» then decide ((attribution14.drop 33).take 3 = ["אמר", "ר'", "שמעון"]) else
  false

theorem identify (o : Bool) (n : Nat) :
    (participant «rav-pappa» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (1<test «abaye» o n ↔ o=true ∧ 1<n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem objection (o : Bool) (n : Nat) :
    (participant «shimon-bar-yochai» = true) ∧
    (test «rav-pappa» o n≤1 ∧ (test «abaye» o n=test «rav-pappa» o n ↔ o=false ∨ n=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rav-pappa»] at * <;> grind

theorem compareCounts (o : Bool) (n : Nat) :
    (participant «rav-pappa» = true) ∧
    (test «abaye» o n = CourtFinality.test «shimon-bar-yochai» o n) := by
  refine ⟨by decide, ?_⟩
  cases o <;> simp [test, CourtFinality.test, Nat.min_comm]

end Talmud.OathLocationInference
