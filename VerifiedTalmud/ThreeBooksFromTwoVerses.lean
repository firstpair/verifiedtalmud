import VerifiedTalmud.Catalog
/-! 16b:13–14. “Blotted out of the book” is the book of the wholly wicked, “of the living” that of the wholly righteous, “not written with the righteous” that of the middling: one book each, three in all. Rabbi Avin, who cites this verse, is left unnamed because the catalog cannot settle which Rabbi Avin he is. He derives them from Exodus 32:32, “blot me out of Your book which You have written”, rather than Psalms 69:29; the function returns the chapter each derivation uses. -/
namespace Talmud.ThreeBooksFromTwoVerses
open Catalog

def paragraph13 : List String := ["א\"ר", "אבין", "מאי", "קרא", "(תהלים", "סט,", "כט)", "ימחו", "מספר", "חיים", "ועם", "צדיקים", "אל", "יכתבו", "ימחו", "מספר", "זה", "ספרן", "של", "רשעים", "גמורין", "חיים", "זה", "ספרן", "של", "צדיקים", "ועם", "צדיקים", "אל", "יכתבו", "זה", "ספרן", "של", "בינוניים"]
def paragraph14 : List String := ["ר\"נ", "בר", "יצחק", "אמר", "מהכא", "(שמות", "לב,", "לב)", "ואם", "אין", "מחני", "נא", "מספרך", "אשר", "כתבת", "מחני", "נא", "זה", "ספרן", "של", "רשעים", "מספרך", "זה", "ספרן", "של", "צדיקים", "אשר", "כתבת", "זה", "ספרן", "של", "בינוניים"]

def words : List String := paragraph13 ++ paragraph14
abbrev books (wicked righteous middling : Nat) : Nat := wicked + righteous + middling
abbrev sourceChapter (p : Person) : Nat := if p = «rav-nahman-b-yitzhak» then 32 else 69

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 34).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 7 = ["ימחו", "מספר", "זה", "ספרן", "של", "רשעים", "גמורין"]) ∧
    (a = 1 → b = 1 → c = 1 → books a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold books
  omega

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 49).take 6 = ["מחני", "נא", "זה", "ספרן", "של", "רשעים"]) ∧
    (sourceChapter «rav-nahman-b-yitzhak» = 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeBooksFromTwoVerses
