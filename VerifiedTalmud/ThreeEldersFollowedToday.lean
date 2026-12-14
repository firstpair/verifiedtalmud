import VerifiedTalmud.Catalog
/-! 136b:11–13. Count Rabbi Ilai on the first shearing, Rabbi Yehuda ben Beteira on words of Torah and Rabbi Yoshiya on mixed seeds. Rabbi Yehuda ben Beteira is not linked because two sages bear the name. All three kinds must be sown in a single throw of the hand. -/
namespace Talmud.ThreeEldersFollowedToday
open Catalog

def paragraph11 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "האידנא", "נהוג", "עלמא", "כהני", "תלת", "סבי", "כר'", "אלעאי", "בראשית", "הגז", "דתניא", "רבי", "אלעאי", "אומר", "ראשית", "הגז", "אינו", "נוהג", "אלא", "בארץ"]
def paragraph12 : List String := ["וכר'", "יהודה", "בן", "בתירה", "בדברי", "תורה", "דתניא", "ר'", "יהודה", "בן", "בתירה", "אומר", "אין", "דברי", "תורה", "מקבלין", "טומאה"]
def paragraph13 : List String := ["וכר'", "יאשיה", "בכלאים", "דתניא", "רבי", "יאשיה", "אומר", "לעולם", "אין", "חייב", "עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev liableForMixture (wheat barley grapeSeed : Bool) := wheat && barley && grapeSeed

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-ilai-(i)» then decide ((words.drop 16).take 3 = ["רבי", "אלעאי", "אומר"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 46).take 3 = ["רבי", "יאשיה", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 8).take 3 = ["כהני", "תלת", "סבי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w b g : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 52).take 7 = ["עד", "שיזרע", "חטה", "ושעורה", "וחרצן", "במפולת", "יד:"]) ∧
    (liableForMixture w b g = true ↔ w = true ∧ b = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> cases g <;> decide

end Talmud.ThreeEldersFollowedToday
