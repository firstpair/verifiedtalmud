import VerifiedTalmud.Catalog
/-! 17a:9–10. The first flag says the sin included heresy, the second that the sinner repented fully. The verse is read as death for one who returns from heresy; without heresy repentance does not bring death. She called her sin the lightest, which shows heresy too; she did not die because she did not repent properly, whereas full return from heresy brings death. -/
namespace Talmud.RepentingFromHeresyAndDeath
open Catalog

def paragraph9 : List String := ["למימרא", "דכל", "הפורש", "ממינות", "מיית", "והא", "ההיא", "דאתאי", "לקמיה", "דרב", "חסדא", "ואמרה", "ליה", "קלה", "שבקלות", "עשתה", "בנה", "הקטן", "מבנה", "הגדול", "ואמר", "לה", "רב", "חסדא", "טרחו", "לה", "בזוודתא", "ולא", "מתה"]
def paragraph10 : List String := ["מדקאמרה", "קלה", "שבקלות", "עשתה", "מכלל", "דמינות", "[נמי]", "הויא", "בה", "ההוא", "דלא", "הדרא", "בה", "שפיר", "ומש\"ה", "לא", "מתה"]

def words : List String := paragraph9 ++ paragraph10
abbrev diesOnLeaving (heresy fullyRepented : Bool) : Bool := heresy && fullyRepented

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 22).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 7 = ["קלה", "שבקלות", "עשתה", "בנה", "הקטן", "מבנה", "הגדול"]) ∧
    (diesOnLeaving false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 38).take 5 = ["ההוא", "דלא", "הדרא", "בה", "שפיר"]) ∧
    (diesOnLeaving true false = false ∧ diesOnLeaving true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepentingFromHeresyAndDeath
