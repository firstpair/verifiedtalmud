import VerifiedTalmud.Catalog
/-! 34a:18–19. Instrument 1 is the shofar, 2 trumpets. First flag: the law is learned from the wilderness alone; second: the verse in Psalms 81:4 is applied. From the wilderness alone one would use trumpets; the Psalm specifies the shofar. First flag: the day is a festival; second: the moon is covered on it. Only Rosh HaShana, on the first of the month, meets both, and the verse there says “shofar”. -/
namespace Talmud.ShofarNotTrumpetsOnTheCoveredMoon
open Catalog

def paragraph18 : List String := ["ולהאי", "תנא", "דמייתי", "לה", "ממדבר", "אי", "מה", "להלן", "חצוצרות", "אף", "כאן", "חצוצרות"]
def paragraph19 : List String := ["ת\"ל", "(תהלים", "פא,", "ד)", "תקעו", "בחדש", "שופר", "בכסה", "ליום", "חגנו", "אי", "זהו", "חג", "שהחדש", "מתכסה", "בו", "הוי", "אומר", "זה", "ר\"ה", "וקאמר", "רחמנא", "שופר"]

def words : List String := paragraph18 ++ paragraph19
abbrev instrument (fromWilderness psalmVerse : Bool) : Nat := if psalmVerse then 1 else if fromWilderness then 2 else 1
abbrev isRoshHashana (festival moonCovered : Bool) : Bool := festival && moonCovered

theorem textualCase (w : Bool) :
    ((words.drop 9).take 3 = ["אף", "כאן", "חצוצרות"]) ∧
    (instrument true false = 2 ∧ instrument w true = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f m : Bool) :
    ((words.drop 22).take 6 = ["אי", "זהו", "חג", "שהחדש", "מתכסה", "בו"]) ∧
    (isRoshHashana true true = true ∧ isRoshHashana f false = false ∧ isRoshHashana false m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.ShofarNotTrumpetsOnTheCoveredMoon
