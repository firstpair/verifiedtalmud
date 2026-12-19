import VerifiedTalmud.Catalog
/-! 3b:12–13. On the first resolution, hold the intended return to the original courtyard fixed. Vary only whether the inadvertent act is subject to the deliberate-act penalty. As in Rava’s question to Rav Naḥman, fix inadvertence and vary the destination. Bringing the fruit back is distinguished from completing a transfer elsewhere. -/
namespace Talmud.ReturningFruitToTheSameCourtyard
open Catalog

def paragraph12 : List String := ["ואיבעית", "אימא", "אידי", "ואידי", "בשוגג", "והכא", "בקנסו", "שוגג", "אטו", "מזיד", "קמיפלגי", "מר", "סבר", "קנסו", "שוגג", "אטו", "מזיד", "ומר", "סבר", "לא", "קנסו", "שוגג", "אטו", "מזיד"]
def paragraph13 : List String := ["ואיבעית", "אימא", "לעולם", "לא", "קנסו", "ולא", "קשיא", "כאן", "לאותה", "חצר"]

def words : List String := paragraph12 ++ paragraph13
def context4ap1 : List String := ["כאן", "לחצר", "אחרת", "כדבעא", "מיניה", "רבא", "מר\"נ", "היתה", "ידו", "מלאה", "פירות", "והוציאה", "לחוץ", "מהו", "להחזירה", "לאותה", "חצר", "א\"ל", "מותר", "לחצר", "אחרת", "מהו", "א\"ל", "אסור"]
def mayReturn (mistake penalize same : Bool) := mistake && !penalize && same
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context4ap1.drop 5).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context4ap1.drop 6).take 1 = ["מר\"נ"]) else
  false

theorem textualCase (mistake : Bool) :
    ((words.drop 2).take 3 = ["אידי", "ואידי", "בשוגג"] ∧
     (words.drop 11).take 13 = ["מר", "סבר", "קנסו", "שוגג", "אטו", "מזיד", "ומר", "סבר", "לא", "קנסו", "שוגג", "אטו", "מזיד"]) ∧
    (mayReturn mistake true true ≠ mayReturn mistake false true ↔ mistake = true) := by
  refine ⟨by decide, ?_⟩
  cases mistake <;> decide

theorem consequence (same other : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 26).take 8 = ["לעולם", "לא", "קנסו", "ולא", "קשיא", "כאן", "לאותה", "חצר"]) ∧
    (((context4ap1.drop 13).take 11 = ["מהו", "להחזירה", "לאותה", "חצר", "א\"ל", "מותר", "לחצר", "אחרת", "מהו", "א\"ל", "אסור"]) ∧ (mayReturn true false same ≠ mayReturn true false other ↔ same ≠ other)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases same <;> cases other <;> decide

end Talmud.ReturningFruitToTheSameCourtyard
