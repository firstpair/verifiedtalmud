import VerifiedTalmud.Catalog
/-! 7a:2–3. The flags mark excessive fear and that it is imposed on one’s household. Such fear led the household of Rabbi Ḥanina ben Gamliel to try to feed him a limb from a living animal. The flags mark a righteous person and that God guards even the animals of the righteous from error. All the more so the righteous themselves; so they only tried. -/
namespace Talmud.ExcessiveFearInTheHousehold
open Catalog

def paragraph2 : List String := ["א\"ר", "אבהו", "לעולם", "אל", "יטיל", "אדם", "אימה", "יתירה", "בתוך", "ביתו", "שהרי", "אדם", "גדול", "הטיל", "אימה", "יתירה", "בתוך", "ביתו", "והאכילוהו", "דבר", "גדול"]
def paragraph3 : List String := ["ומנו", "ר'", "חנינא", "בן", "גמליאל", "האכילוהו", "ס\"ד", "השתא", "בהמתן", "של", "צדיקים", "אין", "הקב\"ה", "מביא", "תקלה", "על", "ידם", "צדיקים", "עצמן", "לא", "כ\"ש"]

def words : List String := paragraph2 ++ paragraph3
abbrev mishap (excessiveFear household : Bool) : Bool := excessiveFear && household
abbrev protectedRighteous (righteous animalsProtected : Bool) : Bool := righteous && animalsProtected

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["א\"ר", "אבהו", "לעולם"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 23).take 3 = ["חנינא", "בן", "גמליאל"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 3).take 6 = ["אל", "יטיל", "אדם", "אימה", "יתירה", "בתוך"]) ∧
    (mishap f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (r a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 29).take 6 = ["בהמתן", "של", "צדיקים", "אין", "הקב\"ה", "מביא"]) ∧
    (protectedRighteous r a = true ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.ExcessiveFearInTheHousehold
