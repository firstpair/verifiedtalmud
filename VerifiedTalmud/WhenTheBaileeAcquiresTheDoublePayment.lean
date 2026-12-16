import VerifiedTalmud.Catalog
/-! 34a:3–7. Assume the original deposit was effective. The first formulation reserves bodily increase, answering Rabbi Zeira. The later acquisition immediately before theft fails if the animal is then in a marsh. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan accepting a commitment to pay. Opposing inferences from the two clauses leave the mishna alone inconclusive. -/
namespace Talmud.WhenTheBaileeAcquiresTheDoublePayment
open Catalog

def paragraph3 : List String := ["ומאי", "פסקא", "סתמא", "דמלתא", "שבחא", "דאתא", "מעלמא", "עביד", "איניש", "דמקני", "שבחא", "דמגופה", "לא", "עביד", "איניש", "דמקני"]
def paragraph4 : List String := ["איכא", "דאמרי", "אמר", "רבא", "נעשה", "כאומר", "לו", "לכשתגנב", "ותרצה", "ותשלמני", "סמוך", "לגניבתה", "קנויה", "לך", "מאי", "בינייהו"]
def paragraph5 : List String := ["איכא", "בינייהו", "קושיא", "דרבי", "זירא", "אי", "נמי", "דקיימא", "באגם:"]
def paragraph6 : List String := ["שילם", "ולא", "רצה", "לישבע", "[וכו']:", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לא", "שילם", "שילם", "ממש", "אלא", "כיון", "שאמר", "הריני", "משלם", "אע\"פ", "שלא", "שילם"]
def paragraph7 : List String := ["תנן", "שילם", "ולא", "רצה", "לישבע", "שילם", "אין", "לא", "שילם", "לא", "אימא", "סיפא", "נשבע", "ולא", "רצה", "לשלם", "טעמא", "דלא", "רצה", "הא", "רצה", "אע\"פ", "שלא", "שילם", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev transfer227 (late marsh externalGain : Bool) := externalGain && !(late && marsh)
abbrev choice227 (undertook paid : Bool) := undertook || paid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «rav-zera» then decide ((words.drop 35).take 2 = ["דרבי", "זירא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 47).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 6 = ["שבחא", "דאתא", "מעלמא", "עביד", "איניש", "דמקני"] ∧
     (words.drop 26).take 4 = ["סמוך", "לגניבתה", "קנויה", "לך"] ∧
     (words.drop 34).take 7 = ["קושיא", "דרבי", "זירא", "אי", "נמי", "דקיימא", "באגם:"]) ∧
    (transfer227 false m true ≠ transfer227 true m true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 5 = ["חייא", "בר", "אבא", "א\"ר", "יוחנן"] ∧
     (words.drop 57).take 7 = ["כיון", "שאמר", "הריני", "משלם", "אע\"פ", "שלא", "שילם"] ∧
     (words.drop 88).take 5 = ["אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧
    (choice227 true false = true ∧ choice227 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenTheBaileeAcquiresTheDoublePayment
