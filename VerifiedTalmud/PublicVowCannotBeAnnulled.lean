import VerifiedTalmud.Catalog
/-! 35b:5–8. First flag: the vow was taken in public; second: she is married. The court administers it in public, and her husband cannot nullify such a vow. First flag: the view of Rav Naḥman; second: the vow was stated in detail. -/
namespace Talmud.PublicVowCannotBeAnnulled
open Catalog

def paragraph5 : List String := ["רב", "נחמן", "אמר", "אפי'", "ניסת", "ניסת", "ודאי", "מיפר", "לה", "בעל", "דמדרינן", "לה", "ברבים"]
def paragraph6 : List String := ["מיתיבי", "ניסת", "גובה", "כתובתה", "אם", "נדרה", "מאי", "לאו", "נדרה", "השתא", "לא", "דנדרה", "מעיקרא"]
def paragraph7 : List String := ["והתניא", "ניסת", "נודרת", "וגובה", "כתובתה", "תנאי", "היא", "דאיכא", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "יש", "לו", "הפרה", "ואיכא", "למאן", "דאמר", "אין", "לו", "הפרה"]
def paragraph8 : List String := ["איבעיא", "להו", "צריך", "לפרט", "את", "הנדר", "או", "אינו", "צריך", "רב", "נחמן", "אמר", "אינו", "צריך", "רב", "פפא", "אמר", "צריך"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev husbandCanNullify (inPublic married : Bool) : Bool := married && !inPublic
abbrev annulmentValid (nachmanView detailed : Bool) : Bool := nachmanView || detailed

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 1 = ["נחמן"]) else
  if p = «rav-pappa» then decide ((words.drop 63).take 1 = ["פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 8 = ["ניסת", "ודאי", "מיפר", "לה", "בעל", "דמדרינן", "לה", "ברבים"]) ∧
    (husbandCanNullify true true = false ∧ husbandCanNullify false true = true ∧ husbandCanNullify p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 57).take 9 = ["רב", "נחמן", "אמר", "אינו", "צריך", "רב", "פפא", "אמר", "צריך"]) ∧
    (annulmentValid true false = true ∧ annulmentValid false false = false ∧ annulmentValid v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.PublicVowCannotBeAnnulled
