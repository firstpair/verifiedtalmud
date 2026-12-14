import VerifiedTalmud.Catalog
/-! 32b:26–29. Read the resolution with Rav Yosef’s distinction. For the threatening encounter model shortening as preferred whenever possible. Hold the encounter fixed while comparing the time available for a shorter prayer. -/
namespace Talmud.JosephPrayerAlternatives
open Catalog

def paragraph26 : List String := ["אפילו", "המלך", "שואל", "בשלומו", "לא", "ישיבנו:"]
def paragraph27 : List String := ["אמר", "רב", "יוסף", "לא", "שנו", "אלא", "למלכי", "ישראל", "אבל", "למלכי", "עכו\"ם", "פוסק"]
def paragraph28 : List String := ["מיתיבי", "המתפלל", "וראה", "אנס", "בא", "כנגדו", "ראה", "קרון", "בא", "כנגדו", "לא", "יהא", "מפסיק", "אלא", "מקצר", "ועולה"]
def paragraph29 : List String := ["לא", "קשיא", "הא", "דאפשר", "לקצר", "(יקצר", "ואם", "לאו", "פוסק)"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29
abbrev interruptNow (who : Person) (danger canShorten : Bool) := decide (who = «rav-yosef-b-chiyya») && danger && !canShorten
abbrev abridge (danger canShorten : Bool) := danger && canShorten

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 1 = ["יוסף"]) else
  false

theorem textualCase (danger canShorten : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 8 = ["אמר", "רב", "יוסף", "לא", "שנו", "אלא", "למלכי", "ישראל"] ∧
     (words.drop 36).take 3 = ["הא", "דאפשר", "לקצר"]) ∧
    ((interruptNow «rav-yosef-b-chiyya» danger canShorten ≠ abridge danger canShorten) ↔ danger = true) := by
  refine ⟨by decide, ?_⟩
  cases danger <;> cases canShorten <;> decide

theorem consequence (d x y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 6 = ["לא", "יהא", "מפסיק", "אלא", "מקצר", "ועולה"]) ∧
    (interruptNow «rav-yosef-b-chiyya» d x ≠ interruptNow «rav-yosef-b-chiyya» d y ↔ d = true ∧ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases x <;> cases y <;> decide

end Talmud.JosephPrayerAlternatives
