import VerifiedTalmud.Catalog
/-! 20b:9–12. Verses: 1 Rabbi Yoḥanan, “from evening to evening” (Leviticus 23:32); 2 Reish Lakish, “until the twenty-first day of the month in the evening” (Exodus 12:18). The first flag selects Abaye’s account (only the exegesis differs, no practical case), otherwise Rava’s; the second flag marks the case of midnight, where on Rava’s account the two derivations lead to different results. -/
namespace Talmud.NightAndDayOfTheNewMonth
open Catalog

def paragraph9 : List String := ["אמר", "מר", "צריך", "שיהא", "לילה", "ויום", "מן", "החדש", "מנלן", "ר'", "יוחנן", "אמר", "(ויקרא", "כג,", "לב)", "מערב", "עד", "ערב"]
def paragraph10 : List String := ["ריש", "לקיש", "אמר", "(שמות", "יב,", "יח)", "עד", "יום", "האחד", "ועשרים", "לחדש", "בערב"]
def paragraph11 : List String := ["מאי", "בינייהו", "אביי", "אמר", "משמעות", "דורשין", "איכא", "בינייהו"]
def paragraph12 : List String := ["רבא", "אמר", "חצות", "לילה", "איכא", "בינייהו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev verseOf (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0
abbrev viewsDiffer (abayeAccount midnightCase : Bool) : Bool := if abayeAccount then false else midnightCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 3 = ["ריש", "לקיש", "אמר"]) else
  if p = «abaye» then decide ((words.drop 32).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["מערב", "עד", "ערב"] ∧
     (words.drop 24).take 6 = ["עד", "יום", "האחד", "ועשרים", "לחדש", "בערב"]) ∧
    (verseOf «rabbi-yochanan-b-napacha» = 1 ∧ verseOf «rabbi-shimon-b-lakish» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 4 = ["משמעות", "דורשין", "איכא", "בינייהו"] ∧
     (words.drop 40).take 4 = ["חצות", "לילה", "איכא", "בינייהו"]) ∧
    (viewsDiffer a m = true ↔ (a = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.NightAndDayOfTheNewMonth
