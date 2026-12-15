import VerifiedTalmud.Catalog
/-! 39b:10. The first number is the count of priestly blessings, the second the verses said for each. One “Bless the Lord” verse is said for each of the three blessings. The first flag says the priests are blessing, the second that the people say a verse. They are said while the priests bless. -/
namespace Talmud.VersesDuringThePriestlyBlessing
open Catalog

def words : List String := ["בזמן", "שהכהנים", "מברכים", "את", "העם", "מה", "הן", "אומרים", "אמר", "ר'", "זירא", "אמר", "רב", "חסדא", "(תהלים", "קג,", "כ)", "ברכו", "ה'", "מלאכיו", "גבורי", "כח", "וגו'", "ברכו", "ה'", "כל", "צבאיו", "משרתיו", "עושי", "רצונו", "ברכו", "ה'", "כל", "מעשיו", "בכל", "מקומות", "ממשלתו", "ברכי", "נפשי", "את", "ה'"]

abbrev responseCount (blessings versesEach : Nat) : Nat := blessings * versesEach
abbrev respondsWhile (priestsBlessing saysVerse : Bool) : Bool := priestsBlessing && saysVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["ר'", "זירא"]) else
  if p = «rav-chisda» then decide ((words.drop 11).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 23).take 4 = ["ברכו", "ה'", "כל", "צבאיו"]) ∧
    (responseCount 3 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 8 = ["בזמן", "שהכהנים", "מברכים", "את", "העם", "מה", "הן", "אומרים"]) ∧
    (respondsWhile true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VersesDuringThePriestlyBlessing
