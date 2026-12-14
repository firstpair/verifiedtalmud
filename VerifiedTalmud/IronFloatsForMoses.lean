import VerifiedTalmud.Catalog
/-! 13a:15. Iron floated for Elisha, disciple of Elijah, who was disciple of Moses. Rank counts steps from Moses: Moses 0, Elijah 1, Elisha 2; the flag is the incident with Elisha. By a fortiori reasoning: if iron floated for Elisha, two steps removed, all the more for Moses himself, and for Elijah between them. -/
namespace Talmud.IronFloatsForMoses
open Catalog

def words : List String := ["ואל", "תתמה", "היאך", "ברזל", "צף", "שהרי", "כתיב", "(מלכים", "ב", "ו,", "ה)", "ויהי", "האחד", "מפיל", "הקורה", "ואת", "הברזל", "נפל", "אל", "המים", "וגו'", "אהה", "אדוני", "והוא", "שאול", "ויאמר", "איש", "האלהים", "אנה", "נפל", "ויראהו", "את", "המקום", "ויקצב", "עץ", "וישלך", "שמה", "ויצף", "הברזל", "והלא", "דברים", "ק\"ו", "ומה", "אלישע", "תלמידו", "של", "אליהו", "ואליהו", "תלמידו", "של", "משה", "צף", "ברזל", "מפניו", "מפני", "משה", "רבינו", "על", "אחת", "כמה", "וכמה"]

abbrev floatsFor (rank : Nat) (elishaCase : Bool) : Bool := elishaCase && rank ≤ 2

def inPassage (p : Person) : Bool :=
  if p = «elisha» then decide ((words.drop 42).take 2 = ["ומה", "אלישע"]) else
  if p = «elijah» then decide ((words.drop 44).take 3 = ["תלמידו", "של", "אליהו"]) else
  if p = «moses» then decide ((words.drop 48).take 3 = ["תלמידו", "של", "משה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 33).take 6 = ["ויקצב", "עץ", "וישלך", "שמה", "ויצף", "הברזל"]) ∧
    (floatsFor 2 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «elisha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «moses» = true ∧
     (words.drop 42).take 19 = ["ומה", "אלישע", "תלמידו", "של", "אליהו", "ואליהו", "תלמידו", "של", "משה", "צף", "ברזל", "מפניו", "מפני", "משה", "רבינו", "על", "אחת", "כמה", "וכמה"]) ∧
    (floatsFor 0 e = floatsFor 2 e ∧ floatsFor 1 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IronFloatsForMoses
