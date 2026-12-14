import VerifiedTalmud.Catalog
/-! 120b:15. The second flag is set, as Rav Hoshaya explains the baraita: another cause may have hastened the death. The second flag is the concern that the wind, or the victim’s own movement, hastened the death. Without that concern the wound alone would bring exile. -/
namespace Talmud.WindMayHaveHastenedDeath
open Catalog

def words : List String := ["אלא", "מעתה", "יהא", "גולה", "על", "ידו", "אלמה", "תניא", "שחט", "שנים", "או", "רוב", "שנים", "הרי", "זה", "אינו", "גולה", "הא", "איתמר", "עלה", "אמר", "רב", "הושעיא", "חיישינן", "שמא", "הרוח", "בלבלתו", "אי", "נמי", "שמא", "איהו"]

abbrev exiled (cutBothPassages otherCausePossible : Bool) := cutBothPassages && !otherCausePossible

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 22).take 1 = ["הושעיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 8).take 9 = ["שחט", "שנים", "או", "רוב", "שנים", "הרי", "זה", "אינו", "גולה"]) ∧
    (exiled c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 23).take 4 = ["חיישינן", "שמא", "הרוח", "בלבלתו"]) ∧
    (exiled true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WindMayHaveHastenedDeath
