import VerifiedTalmud.Catalog
/-! 30b:5. Rabbi Zeira sees Rabbi Ḥiyya bar Abba pray twice. Within the two proposed explanations, ruling out lack of concentration leaves omission of the New Moon mention as the only candidate. Without the argument against lack of concentration, the mere repetition of prayer is compatible with either value of the New Moon omission. -/
namespace Talmud.TwoPrayersAtTheNewMoon
open Catalog

def words : List String := ["איתמר", "רב", "יצחק", "בר", "אבדימי", "משום", "רבינו", "אמר", "הלכה", "כר'", "יהודה", "שאמר", "משום", "ראב\"ע", "ר'", "חייא", "בר", "אבא", "צלי", "והדר", "צלי", "א\"ל", "רבי", "זירא", "מאי", "טעמא", "עביד", "מר", "הכי", "אילימא", "משום", "דלא", "כוון", "מר", "דעתיה", "והאמר", "ר\"א", "לעולם", "ימוד", "אדם", "את", "עצמו", "אם", "יכול", "לכוין", "את", "לבו", "יתפלל", "ואם", "לאו", "אל", "יתפלל", "אלא", "דלא", "אדכר", "מר", "דריש", "ירחא"]

def candidates (prayedAgain concentration newMoonOmitted : Bool) := prayedAgain && (!concentration || newMoonOmitted)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rav-zera» then decide ((words.drop 22).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 3 = ["צלי", "והדר", "צלי"] ∧
     (words.drop 29).take 6 = ["אילימא", "משום", "דלא", "כוון", "מר", "דעתיה"] ∧
     (words.drop 52).take 6 = ["אלא", "דלא", "אדכר", "מר", "דריש", "ירחא"]) ∧
    (candidates true true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 29).take 6 = ["אילימא", "משום", "דלא", "כוון", "מר", "דעתיה"] ∧
     (words.drop 52).take 6 = ["אלא", "דלא", "אדכר", "מר", "דריש", "ירחא"]) ∧
    (candidates true false m = true ∧ candidates true false (!m) = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoPrayersAtTheNewMoon
