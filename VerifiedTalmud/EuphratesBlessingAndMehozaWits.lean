import VerifiedTalmud.Catalog
/-! 59b:3–5. At a stretch the Persians did not alter: once at the bridge of Babylonia, now above Bei Shevor, or for Rav Yosef above Ihi Dekira. The second flag marks an unaltered stretch. Rabbi Yitzḥak, cited by abbreviation, is not named. Because they drink the water of the Tigris; the first flag marks that, the second residence in Meḥoza. -/
namespace Talmud.EuphratesBlessingAndMehozaWits
open Catalog

def paragraph3 : List String := ["ואמר", "רמי", "בר", "אבא", "א\"ר", "יצחק", "הרואה", "פרת", "אגשרא", "דבבל", "אומר", "ברוך", "עושה", "בראשית", "והאידנא", "דשניוה", "פרסאי", "מבי", "שבור", "ולעיל", "רב", "יוסף", "אמר", "מאיהי", "דקירא", "ולעיל", "ואמר", "רמי", "בר", "אבא", "הרואה", "דגלת", "אגשרא", "דשביסתנא", "אומר", "ברוך", "עושה", "בראשית"]
def paragraph4 : List String := ["מאי", "(בראשית", "ב,", "יד)", "חדקל", "א\"ר", "אשי", "שמימיו", "חדין", "וקלין", "מאי", "פרת", "שמימיו", "פרין", "ורבין"]
def paragraph5 : List String := ["ואמר", "רבא", "האי", "דחריפי", "בני", "מחוזא", "משום", "דשתו", "מיא", "דדגלת", "האי", "דגיחורי", "משום", "דמשמשי", "ביממא", "והאי", "דניידי", "עינייהו", "משום", "דדיירו", "בבית", "אפל:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev blessesCreation (seesRiver unchangedStretch : Bool) := seesRiver && unchangedStretch
abbrev sharpWitted (drinksTigris inMehoza : Bool) := drinksTigris

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 1).take 3 = ["רמי", "בר", "אבא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 44).take 2 = ["אשי", "שמימיו"]) else
  if p = «rava» then decide ((words.drop 53).take 2 = ["ואמר", "רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["הרואה", "פרת", "אגשרא", "דבבל", "אומר", "ברוך", "עושה", "בראשית"]) ∧
    (blessesCreation true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 59).take 4 = ["משום", "דשתו", "מיא", "דדגלת"]) ∧
    (sharpWitted true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EuphratesBlessingAndMehozaWits
