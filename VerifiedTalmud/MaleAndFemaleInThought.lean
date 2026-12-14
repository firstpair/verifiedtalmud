import VerifiedTalmud.Catalog
/-! 18a:22–23. The first flag takes the view that the side was a face; the second Rabbi Abbahu’s reading that two were created in thought. On the face view the verse fits as written. Rabbi Abbahu sets the verse against in the image of God He created him: two were intended and only one was created. On the tail view the verse fits only by that reading. -/
namespace Talmud.MaleAndFemaleInThought
open Catalog

def paragraph22 : List String := ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב", "(בראשית", "ה,", "ב)", "זכר", "ונקבה", "בראם", "אלא", "למאן", "דאמר", "זנב", "מאי", "זכר", "ונקבה", "בראם"]
def paragraph23 : List String := ["לכדר'", "אבהו", "דר'", "אבהו", "רמי", "כתיב", "זכר", "ונקבה", "בראם", "וכתיב", "(בראשית", "א,", "כז)", "(כי)", "בצלם", "אלהים", "ברא", "אותו", "בתחלה", "עלתה", "במחשבה", "לבראות", "שנים", "ולבסוף", "לא", "נברא", "אלא", "אחד"]

def words : List String := paragraph22 ++ paragraph23
abbrev fitsVerse (faceView twoInThought : Bool) := faceView || twoInThought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 23).take 2 = ["אבהו", "רמי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 6 = ["בשלמא", "למאן", "דאמר", "פרצוף", "היינו", "דכתיב"]) ∧
    (fitsVerse true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 38).take 10 = ["בתחלה", "עלתה", "במחשבה", "לבראות", "שנים", "ולבסוף", "לא", "נברא", "אלא", "אחד"]) ∧
    (fitsVerse false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MaleAndFemaleInThought
