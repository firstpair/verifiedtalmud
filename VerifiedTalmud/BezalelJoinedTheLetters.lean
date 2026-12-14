import VerifiedTalmud.Catalog
/-! 55a:13. The flags mark wisdom, understanding and knowledge, the three with which heaven and earth were made. Bezalel knew how to join the letters of creation; lacking knowledge, the third attribute, one could not. Bezalel was filled with wisdom, understanding and knowledge, the three attributes the verses in Proverbs ascribe to creation; given the first two, knowledge completes the set. -/
namespace Talmud.BezalelJoinedTheLetters
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "יודע", "היה", "בצלאל", "לצרף", "אותיות", "שנבראו", "בהן", "שמים", "וארץ", "כתיב", "הכא", "(שמות", "לה,", "לא)", "וימלא", "אותו", "רוח", "אלהים", "בחכמה", "ובתבונה", "ובדעת", "וכתיב", "התם", "(משלי", "ג,", "יט)", "ה'", "בחכמה", "יסד", "ארץ", "כונן", "שמים", "בתבונה", "וכתיב", "(משלי", "ג,", "כ)", "בדעתו", "תהומות", "נבקעו"]

abbrev joinsLetters (wisdom understanding knowledge : Bool) : Bool := wisdom && understanding && knowledge

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "יודע"]) else
  if p = «betzalel» then decide ((words.drop 7).take 1 = ["בצלאל"]) else
  false

theorem textualCase (w u : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «betzalel» = true ∧
     (words.drop 5).take 5 = ["יודע", "היה", "בצלאל", "לצרף", "אותיות"]) ∧
    (joinsLetters w u false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases u <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «betzalel» = true ∧
     (words.drop 23).take 3 = ["בחכמה", "ובתבונה", "ובדעת"]) ∧
    (joinsLetters true true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BezalelJoinedTheLetters
