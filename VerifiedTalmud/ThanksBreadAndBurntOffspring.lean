import VerifiedTalmud.Catalog
/-! 18b:13–14. The flags mark an offspring, a substitute and a replacement of the thanks offering. Only the original requires loaves. The first opinion requires one sale after a blemish. Rabbi Eliezer has the animal itself offered, so no sale is counted. -/
namespace Talmud.ThanksBreadAndBurntOffspring
open Catalog

def paragraph13 : List String := ["יכול", "תהא", "שניה", "טעונה", "לחם", "ת\"ל", "יקריבנו", "אחת", "ולא", "שתים", "מנין", "לרבות", "ולדות", "תמורות", "וחליפות", "ת\"ל", "ואם", "על", "תודה", "יכול", "יהו", "כולן", "טעונות", "לחם", "ת\"ל", "על", "זבח", "התודה", "תודה", "טעונה", "לחם", "ולא", "ולדה", "ותמורתה", "וחליפתה", "טעונה", "לחם:"]
def paragraph14 : List String := ["מתני׳", "תמורת", "עולה", "ולד", "תמורה", "ולד", "ולד", "ולדה", "עד", "סוף", "כל", "העולם", "הרי", "אלו", "כעולה", "וטעונין", "הפשט", "וניתוח", "וכליל", "לאשים", "המפריש", "נקבה", "לעולה", "וילדה", "זכר", "ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "עולה", "ר'", "אליעזר", "אומר", "הוא", "עצמו", "יקרב", "עולה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev needsBread (offspring substitute replacement : Bool) := !(offspring || substitute || replacement)
abbrev salesNeeded (followsEliezer : Bool) : Nat := if followsEliezer then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 70).take 2 = ["אליעזר", "אומר"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 9 = ["תודה", "טעונה", "לחם", "ולא", "ולדה", "ותמורתה", "וחליפתה", "טעונה", "לחם:"]) ∧
    (needsBread a b c = true ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 62).take 7 = ["ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "עולה"] ∧
     (words.drop 72).take 4 = ["הוא", "עצמו", "יקרב", "עולה:"]) ∧
    (salesNeeded e = 0 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThanksBreadAndBurntOffspring
