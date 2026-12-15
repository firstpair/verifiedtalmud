import VerifiedTalmud.Catalog
/-! 41a:7–10. The first flag marks a matter learned by juxtaposition, the second a verse that writes the law into it directly. Without such a verse it cannot teach onward. The flags are as before. “With the bull” writes the law into the bull of the communal error itself, so it may teach onward as if written there. -/
namespace Talmud.ExtraVerseForTheCommunalBull
open Catalog

def paragraph7 : List String := ["תניא", "כוותיה", "דרב", "פפא", "ועשה", "כאשר", "עשה", "מה", "ת\"ל", "לפר"]
def paragraph8 : List String := ["לפי", "שנאמר", "(במדבר", "טו,", "כה)", "והם", "הביאו", "את", "קרבנם", "אשה", "לה'", "וגו'", "חטאתם", "אלו", "שעירי", "עבודת", "כוכבים", "שגגתם", "זה", "פר", "העלם", "דבר", "של", "צבור", "חטאתם", "על", "שגגתם", "אמרה", "תורה", "חטאתם", "הרי", "היא", "לך", "כשגגתם"]
def paragraph9 : List String := ["שגגתם", "מהיכן", "למדת", "לא", "בהיקשא", "וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]
def paragraph10 : List String := ["ת\"ל", "לפר", "זה", "פר", "העלם", "דבר", "של", "צבור", "לפר", "זה", "פר", "כהן", "משיח"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayTeachOnward (hekeshSource extraVerse : Bool) : Bool := !hekeshSource || extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["כוותיה", "דרב", "פפא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 49).take 7 = ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]) ∧
    (mayTeachOnward h false = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 57).take 7 = ["לפר", "זה", "פר", "העלם", "דבר", "של", "צבור"]) ∧
    (mayTeachOnward h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ExtraVerseForTheCommunalBull
