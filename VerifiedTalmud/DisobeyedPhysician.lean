import VerifiedTalmud.Catalog
/-! 85a:18–19. The first flag marks an ailment caused by the wound. The second marks a patient who ignored the physician. The baraita excludes a worsening brought on by disobeying the physician, such as eating honey. Abaye’s gloss on the growth and its remedy is not modeled. -/
namespace Talmud.DisobeyedPhysician
open Catalog

def paragraph18 : List String := ["אמר", "מר", "יכול", "אפילו", "שלא", "מחמת", "המכה", "ת\"ל", "רק", "שלא", "מחמת", "המכה", "בעי", "קרא"]
def paragraph19 : List String := ["אמרי", "מאי", "שלא", "מחמת", "המכה", "כדתניא", "הרי", "שעבר", "על", "דברי", "רופא", "ואכל", "דבש", "או", "כל", "מיני", "מתיקה", "מפני", "שדבש", "וכל", "מיני", "מתיקה", "קשין", "למכה", "והעלה", "מכתו", "גרגותני", "יכול", "יהא", "חייב", "לרפאותו", "ת\"ל", "רק", "מאי", "גרגותני", "אמר", "אביי", "נאתא", "כריכתא", "מאי", "אסותיה", "אהלא", "וקירא", "וקלבא"]

def words : List String := paragraph18 ++ paragraph19
abbrev mustHeal (fromWound disobeyed : Bool) := fromWound && !disobeyed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 50).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["יכול", "אפילו", "שלא", "מחמת", "המכה"]) ∧
    (mustHeal false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 6 = ["שעבר", "על", "דברי", "רופא", "ואכל", "דבש"]) ∧
    (mustHeal w d = true ↔ w = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.DisobeyedPhysician
