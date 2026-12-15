import VerifiedTalmud.Catalog
/-! 30b:11. Index the examples by the number of participants followed by the number of animals in the stated cases. Compare only the two initial verdicts of the Mishnah without generalizing to other cases. -/
namespace Talmud.TwoWaysOfCountingInTheMishnah
open Catalog

def words : List String := ["מתני׳", "השוחט", "ב'", "ראשין", "כאחד", "שחיטתו", "כשרה", "שנים", "אוחזין", "בסכין", "ושוחטים", "אפילו", "אחד", "למעלה", "ואחד", "למטה", "שחיטתו", "כשרה", "התיז", "את", "הראש", "בבת", "אחת", "פסולה", "היה", "שוחט", "והתיז", "את", "הראש", "בבת", "אחת", "אם", "יש", "בסכין", "מלא", "צואר", "כשרה"]

inductive Example where | twoAnimals | twoParticipants deriving DecidableEq
abbrev counts (e : Example) := if e = .twoAnimals then (1, 2) else (2, 1)
abbrev verdict (_e : Example) := "כשרה"

theorem textualCase  :
    ((words.drop 1).take 6 = ["השוחט", "ב'", "ראשין", "כאחד", "שחיטתו", "כשרה"] ∧
     (words.drop 7).take 4 = ["שנים", "אוחזין", "בסכין", "ושוחטים"]) ∧
    ((counts .twoAnimals).swap = counts .twoParticipants ∧ counts .twoAnimals ≠ counts .twoParticipants) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e f : Example) :
    ((words.drop 1).take 6 = ["השוחט", "ב'", "ראשין", "כאחד", "שחיטתו", "כשרה"] ∧
     (words.drop 12).take 6 = ["אחד", "למעלה", "ואחד", "למטה", "שחיטתו", "כשרה"]) ∧
    (verdict e = verdict f) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TwoWaysOfCountingInTheMishnah
