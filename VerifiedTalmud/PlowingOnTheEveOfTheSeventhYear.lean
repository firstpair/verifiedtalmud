import VerifiedTalmud.Catalog
/-! 3b:13. Rabbi Akiva argues that another verse already forbids work in the seventh year. The eve of the seventh year is written as year 6. The Gemara cites this to show that the restriction rests on a verse and not only on tradition. -/
namespace Talmud.PlowingOnTheEveOfTheSeventhYear
open Catalog

def words : List String := ["והני", "הלכתא", "נינהו", "קראי", "נינהו", "(דתנן)", "(שמות", "לד,", "כא)", "בחריש", "ובקציר", "תשבות", "ר'", "עקיבא", "אומר", "אין", "צריך", "לומר", "חריש", "וקציר", "של", "שביעית", "שהרי", "כבר", "נאמר", "(ויקרא", "כה,", "ד)", "שדך", "לא", "תזרע", "וכרמך", "לא", "תזמור", "אלא", "חריש", "של", "ערב", "שביעית"]

abbrev yearTaught (seventhAlreadyCovered : Bool) : Nat := if seventhAlreadyCovered then 6 else 7
abbrev plowingForbidden (year : Nat) (verseAddsEve : Bool) := decide (year = 7) || (decide (year = 6) && verseAddsEve)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["עקיבא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 7 = ["אין", "צריך", "לומר", "חריש", "וקציר", "של", "שביעית"] ∧
     (words.drop 28).take 6 = ["שדך", "לא", "תזרע", "וכרמך", "לא", "תזמור"]) ∧
    (yearTaught true = 6 ∧ yearTaught false = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 5 = ["אלא", "חריש", "של", "ערב", "שביעית"]) ∧
    (plowingForbidden 6 e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PlowingOnTheEveOfTheSeventhYear
