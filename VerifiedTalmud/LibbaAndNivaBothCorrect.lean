import VerifiedTalmud.Catalog
/-! 60a:2–3. Both the one who reads libba (fanned) and the one who reads niva (spoke) are not mistaken: two readings. The flags mark that a verse supports the word and that the verse uses the same root: “a flame of fire” for libba and “the fruit of the lips” for niva. -/
namespace Talmud.LibbaAndNivaBothCorrect
open Catalog

def paragraph2 : List String := ["שלח", "ביד", "פקח", "הפקח", "חייב", "וכו':", "אמר", "ר\"נ", "בר", "יצחק", "מאן", "דתני", "ליבה", "לא", "משתבש", "ומאן", "דתני", "ניבה", "לא", "משתבש"]
def paragraph3 : List String := ["מאן", "דתני", "ליבה", "לא", "משתבש", "דכתיב", "(שמות", "ג,", "ב)", "בלבת", "אש", "ומאן", "דתני", "ניבה", "לא", "משתבש", "דכתיב", "(ישעיהו", "נז,", "יט)", "בורא", "ניב", "שפתים:"]

def words : List String := paragraph2 ++ paragraph3
abbrev correctReadings (libba niva : Nat) : Nat := libba + niva
abbrev readingSupported (hasVerse matchesWord : Bool) : Bool := hasVerse && matchesWord

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 7).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 10).take 5 = ["מאן", "דתני", "ליבה", "לא", "משתבש"]) ∧
    (a = 1 → b = 1 → correctReadings a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold correctReadings
  omega

theorem consequence (v m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 29).take 7 = ["בלבת", "אש", "ומאן", "דתני", "ניבה", "לא", "משתבש"]) ∧
    (readingSupported v m = true ↔ v = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

end Talmud.LibbaAndNivaBothCorrect
