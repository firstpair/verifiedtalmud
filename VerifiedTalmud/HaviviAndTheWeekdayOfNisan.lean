import VerifiedTalmud.Catalog
/-! 87b:6. In the four-day reckoning used by the objection to Rav Ashi, only Wednesday can lead to Sunday. Count Sunday as zero. The month begins on the first day of the week in the account of the Tabernacle. In the same calendar calculation any whole number of weeks preserves the result. -/
namespace Talmud.HaviviAndTheWeekdayOfNisan
open Catalog

def words : List String := ["א\"ל", "רב", "חביבי", "מחוזנאה", "לרב", "אשי", "ת\"ש", "(שמות", "מ,", "יז)", "ויהי", "בחדש", "הראשון", "בשנה", "השנית", "באחד", "לחדש", "הוקם", "המשכן", "תנא", "אותו", "יום", "נטל", "עשר", "עטרות", "ראשון", "למעשה", "בראשית", "ראשון", "לנשיאים", "ראשון", "לכהונה", "ראשון", "לעבודה", "ראשון", "לירידת", "האש", "ראשון", "לאכילת", "קדשים", "ראשון", "לשכון", "שכינה", "ראשון", "לברך", "את", "ישראל", "ראשון", "לאיסור", "הבמות", "ראשון", "לחדשים", "ומדריש", "ירחא", "דניסן", "דהאי", "שתא", "חד", "בשבת", "דאשתקד", "[בד']", "בשבת"]

def shift (weekday days : Nat) := (weekday + days) % 7

def inPassage (p : Person) : Bool :=
  if p = «rav-havivi-of-mehoza» then decide ((words.drop 1).take 3 = ["רב", "חביבי", "מחוזנאה"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-havivi-of-mehoza» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 57).take 5 = ["חד", "בשבת", "דאשתקד", "[בד']", "בשבת"]) ∧
    (d < 7 → (shift d 4 = 0 ↔ d = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold shift
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-havivi-of-mehoza» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 3 = ["ראשון", "למעשה", "בראשית"] ∧
     (words.drop 50).take 2 = ["ראשון", "לחדשים"]) ∧
    (shift 3 (4 + 7 * n) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold shift
  omega

end Talmud.HaviviAndTheWeekdayOfNisan
