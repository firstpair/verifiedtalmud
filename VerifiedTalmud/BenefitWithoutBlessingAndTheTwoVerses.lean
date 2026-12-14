import VerifiedTalmud.Catalog
/-! 35a:21. Rav Yehuda in Shmuel’s name. The first flag marks enjoyment, the second a blessing said first. The first flag selects the second verse, the second the time after the blessing. The first verse holds before the blessing, the second after it. -/
namespace Talmud.BenefitWithoutBlessingAndTheTwoVerses
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "הנהנה", "מן", "העוה\"ז", "בלא", "ברכה", "כאילו", "נהנה", "מקדשי", "שמים", "שנא'", "(תהלים", "כד,", "א)", "לה'", "הארץ", "ומלואה", "ר'", "לוי", "רמי", "כתיב", "לה'", "הארץ", "ומלואה", "וכתיב", "(תהלים", "קטו,", "טז)", "השמים", "שמים", "לה'", "והארץ", "נתן", "לבני", "אדם", "לא", "קשיא", "כאן", "קודם", "ברכה"]

abbrev likeSacrilege (benefits blessed : Bool) := benefits && !blessed
abbrev verseApplies (secondVerse afterBlessing : Bool) := if secondVerse then afterBlessing else !afterBlessing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-levi» then decide ((words.drop 23).take 1 = ["לוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 11).take 4 = ["כאילו", "נהנה", "מקדשי", "שמים"]) ∧
    (likeSacrilege true false = true ∧ likeSacrilege b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 40).take 5 = ["לא", "קשיא", "כאן", "קודם", "ברכה"]) ∧
    (verseApplies false a = !a ∧ verseApplies true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BenefitWithoutBlessingAndTheTwoVerses
