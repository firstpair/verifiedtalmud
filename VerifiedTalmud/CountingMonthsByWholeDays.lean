import VerifiedTalmud.Catalog
/-! 5a:11. Use the twenty-nine and thirty day alternatives in the aligned explanation of Rabbi Abba’s teaching. Compare equal whole-day lengths with the sum of one short and one long month. -/
namespace Talmud.CountingMonthsByWholeDays
open Catalog

def words : List String := ["ורבנן", "דקיסרי", "משום", "ר'", "אבא", "אמרו", "מנין", "שאין", "מחשבין", "שעות", "לחדשים", "שנא'", "(במדבר", "יא,", "כ)", "עד", "חדש", "ימים", "ימים", "אתה", "מחשב", "לחדשים", "ואי", "אתה", "מחשב", "שעות", "לחדשים:"]

abbrev validHours (hours : Nat) : Prop := hours = 29 * 24 ∨ hours = 30 * 24

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 2 = ["ר'", "אבא"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 18).take 9 = ["ימים", "אתה", "מחשב", "לחדשים", "ואי", "אתה", "מחשב", "שעות", "לחדשים:"]) ∧
    (validHours h → h % 24 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold validHours
  omega

theorem consequence (h : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 3 = ["עד", "חדש", "ימים"] ∧
     (words.drop 22).take 5 = ["ואי", "אתה", "מחשב", "שעות", "לחדשים:"]) ∧
    (validHours h → h + h ≠ 59 * 24) := by
  refine ⟨by decide, ?_⟩
  unfold validHours
  omega

end Talmud.CountingMonthsByWholeDays
