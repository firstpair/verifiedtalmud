import VerifiedTalmud.Catalog
/-! 16a:7–9. The flags record whether the intent came at a rite before the burning (removal, placement in a vessel, conveying) and whether the intent concerned the handful. At those rites the frankincense is not yet involved, so the handful alone suffices. The flags record intent during the burning of the handful and of the frankincense. Rabbi Meir rules piggul with karet if either carried the intent; the Rabbis require intent over the entire permitting factor. Every case of karet for the Rabbis is one for Rabbi Meir, but not conversely. -/
namespace Talmud.HandfulAndFrankincenseIntent
open Catalog

def paragraph7 : List String := ["יתיב", "רבא", "וקאמר", "לה", "להא", "שמעתא", "איתיביה", "רב", "אחא", "בר", "רב", "הונא", "לרבא", "בד\"א", "בקמיצה", "ובמתן", "כלי", "ובהילוך"]
def paragraph8 : List String := ["[אבל]", "בא", "לו", "להקטרה", "נתן", "את", "הקומץ", "בשתיקה", "ואת", "הלבונה", "במחשבה", "את", "הקומץ", "במחשבה", "ואת", "הלבונה", "בשתיקה", "ר\"מ", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def paragraph9 : List String := ["קתני", "מיהא", "נתן", "את", "הקומץ", "במחשבה", "ואת", "הלבונה", "בשתיקה", "ופליגי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev handfulAlone (beforeBurning intentOnHandful : Bool) := beforeBurning && intentOnHandful
abbrev meirPiggul (handful frankincense : Bool) := handful || frankincense
abbrev rabbisKaret (handful frankincense : Bool) := handful && frankincense

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["לרבא"]) else
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 7).take 5 = ["רב", "אחא", "בר", "רב", "הונא"]) else
  false

theorem textualCase (b i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 14).take 4 = ["בקמיצה", "ובמתן", "כלי", "ובהילוך"]) ∧
    (handfulAlone b i = true ↔ b = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence (h l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rav-huna» = true ∧
     (words.drop 29).take 6 = ["את", "הקומץ", "במחשבה", "ואת", "הלבונה", "בשתיקה"]) ∧
    ((rabbisKaret h l = true → meirPiggul h l = true) ∧ (meirPiggul h l = true ∧ rabbisKaret h l = false ↔ h ≠ l)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.HandfulAndFrankincenseIntent
