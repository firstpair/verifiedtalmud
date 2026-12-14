import VerifiedTalmud.Catalog
/-! 25a:5–7. Four winds blow daily and the north wind blows with all of them, so the west is not singled out. The first flag is the heavenly hosts bowing toward the west; the second reads them as servants who walk backward while bowing, which leaves the question open. -/
namespace Talmud.FrequentWithTheDivinePresence
open Catalog

def paragraph5 : List String := ["א\"ל", "רבא", "לרב", "נחמן", "מאי", "תדירא", "אילימא", "תדירא", "ברוחות", "והא", "אמר", "רב", "חנן", "בר", "אבא", "אמר", "רב", "ד'", "רוחות", "מנשבות", "בכל", "יום", "ורוח", "צפונית", "עם", "כולן", "שאילמלא", "כן", "אין", "העולם", "מתקיים", "אפילו", "שעה", "אחת", "ורוח", "דרומית", "קשה", "מכולן", "ואילמלא", "בן", "נץ", "שמעמידה", "מחרבת", "את", "העולם", "שנאמר", "(איוב", "לט,", "כו)", "המבינתך", "יאבר", "נץ", "יפרוש", "כנפיו", "לתימן"]
def paragraph6 : List String := ["אלא", "מאי", "תדירא", "תדירא", "בשכינה", "דאריב\"ל", "בואו", "ונחזיק", "טובה", "לאבותינו", "שהודיעו", "מקום", "תפלה", "דכתיב", "(נחמיה", "ט,", "ו)", "וצבא", "השמים", "לך", "משתחוים"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "ודלמא", "כעבד", "שנוטל", "פרס", "מרבו", "וחוזר", "לאחוריו", "ומשתחוה", "קשיא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev presenceInWest (luminariesBowWest servantBowsBackward : Bool) := luminariesBowWest && !servantBowsBackward

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  if p = «rav» then decide ((words.drop 10).take 2 = ["אמר", "רב"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 78).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (others north : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 22).take 4 = ["ורוח", "צפונית", "עם", "כולן"]) ∧
    (others = 3 → north = 1 → others + north = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 83).take 6 = ["כעבד", "שנוטל", "פרס", "מרבו", "וחוזר", "לאחוריו"]) ∧
    (presenceInWest true true = false ∧ presenceInWest true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrequentWithTheDivinePresence
