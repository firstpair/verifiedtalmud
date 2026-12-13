import VerifiedTalmud.Catalog
/-! 74b:6–7. Classifying the two examples by the work named for each step leaves shearing as the only shared category. This uses Rabbi Yohanan’s classification of wool. The two triples have six entries but only five distinct categories. Removing the disputed wool triple loses two distinct categories, since one is independently represented in the feather case. -/
namespace Talmud.YohananAndTwoTriplesOfWork
open Catalog

def paragraph6 : List String := ["הגוזז", "את", "הצמר", "והמלבנו:", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הטווה", "צמר", "שעל", "גבי", "בהמה", "בשבת", "חייב", "שלש", "חטאות", "אחת", "משום", "גוזז", "ואחת", "משום", "מנפץ", "ואחת", "משום", "טווה", "רב", "כהנא", "אמר", "אין", "דרך", "גזיזה", "בכך", "ואין", "דרך", "מנפץ", "בכך", "ואין", "דרך", "טווי", "בכך", "ולא", "והתניא", "משמיה", "דרבי", "נחמיה", "שטוף", "בעזים", "וטוו", "בעזים", "אלמא", "טוויה", "על", "גבי", "בהמה", "שמה", "טוויה", "חכמה", "יתירה", "שאני"]
def paragraph7 : List String := ["תנו", "רבנן", "התולש", "את", "הכנף", "והקוטמו", "והמורטו", "חייב", "שלש", "חטאות", "(וא\"ר)", "שמעון", "בן", "לקיש", "תולש", "חייב", "משום", "גוזז", "קוטם", "חייב", "משום", "מחתך", "ממרט", "חייב", "משום", "ממחק:"]

def words : List String := paragraph6 ++ paragraph7
inductive Work where
 | shear | comb | spin | cut | smooth
 deriving DecidableEq
def wool : List Work := [.shear,.comb,.spin]
def feather : List Work := [.shear,.cut,.smooth]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 5).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 74).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (w : Work) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 9 = ["אחת", "משום", "גוזז", "ואחת", "משום", "מנפץ", "ואחת", "משום", "טווה"] ∧
     (words.drop 77).take 12 = ["תולש", "חייב", "משום", "גוזז", "קוטם", "חייב", "משום", "מחתך", "ממרט", "חייב", "משום", "ממחק:"]) ∧
    ((w ∈ wool ∧ w ∈ feather) ↔ w = .shear) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 3 = ["חייב", "שלש", "חטאות"] ∧
     (words.drop 32).take 4 = ["אין", "דרך", "גזיזה", "בכך"] ∧
     (words.drop 68).take 5 = ["והקוטמו", "והמורטו", "חייב", "שלש", "חטאות"]) ∧
    ((wool ++ feather).length = 6 ∧ (wool ++ feather).eraseDups.length = 5 ∧ (wool ++ feather).eraseDups.length - feather.eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTwoTriplesOfWork
