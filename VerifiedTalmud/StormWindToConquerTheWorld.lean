import VerifiedTalmud.Catalog
/-! 13b:3. The first flag marks Nebuchadnezzar’s rule and the second its reaching all nations. Rav Yehuda reports Rav: it went to subdue the whole world under Nebuchadnezzar. So that the nations would not say God gave His children into the hand of a lowly nation: the conqueror of Israel ruled them all. -/
namespace Talmud.StormWindToConquerTheWorld
open Catalog

def words : List String := ["(יחזקאל", "א,", "ד)", "וארא", "והנה", "רוח", "סערה", "באה", "מן", "הצפון", "ענן", "גדול", "ואש", "מתלקחת", "ונוגה", "לו", "סביב", "ומתוכה", "כעין", "החשמל", "מתוך", "האש", "להיכן", "אזל", "אמר", "רב", "יהודה", "אמר", "רב", "שהלך", "לכבוש", "את", "כל", "העולם", "כולו", "תחת", "נבוכדנצר", "הרשע", "וכל", "כך", "למה", "שלא", "יאמרו", "אומות", "העולם", "ביד", "אומה", "שפלה", "מסר", "הקב\"ה", "את", "בניו", "אמר", "הקב\"ה", "מי", "גרם", "לי", "שאהיה", "שמש", "לעובדי", "פסילים", "עונותיהן", "של", "ישראל", "הן", "גרמו", "לי"]

abbrev worldUnder (nebuchadnezzarRules allNations : Bool) := nebuchadnezzarRules && allNations

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 27).take 3 = ["אמר", "רב", "שהלך"]) else
  if p = «nebuchadnezzar» then decide ((words.drop 36).take 1 = ["נבוכדנצר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 29).take 9 = ["שהלך", "לכבוש", "את", "כל", "העולם", "כולו", "תחת", "נבוכדנצר", "הרשע"]) ∧
    (worldUnder n true = n ∧ worldUnder n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «nebuchadnezzar» = true ∧
     (words.drop 45).take 3 = ["ביד", "אומה", "שפלה"]) ∧
    (worldUnder true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.StormWindToConquerTheWorld
