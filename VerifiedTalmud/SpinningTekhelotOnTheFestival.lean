import VerifiedTalmud.Catalog
/-! 19a:4–5. Number the methods: 0 on the thigh, 1 with a stone, 2 with a spindle. Rabbi Eliezer allows only the thigh; Rabbi Yehuda, in his name, allows a stone but not a spindle. With the same numbering: Rav Yehuda in Shmuel’s name, and Rabbi Ḥiyya bar Abba in Rabbi Yoḥanan’s, rule like the Sages: a stone or a spindle is allowed. -/
namespace Talmud.SpinningTekhelotOnTheFestival
open Catalog

def paragraph4 : List String := ["וטווה", "על", "יריכו", "תכלת:", "ת\"ר", "טווה", "אדם", "על", "יריכו", "תכלת", "לציציתו", "אבל", "לא", "באבן", "דברי", "ר'", "אליעזר", "וחכמים", "אומרים", "אף", "באבן", "ר'", "יהודה", "אומר", "משמו", "באבן", "אבל", "לא", "בפלך", "וחכמים", "אומרים", "בין", "באבן", "בין", "בפלך"]
def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "וכן", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הלכה", "בין", "באבן", "בין", "בפלך", "והלכה", "כותב", "כדרכו", "ומוכר", "כדי", "פרנסתו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev maxTool (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 0 else if p = «rabbi-yehudah-b-ilai» then 1 else 2
abbrev halakhaAllows (tool : Nat) : Bool := decide (tool ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 3 = ["דברי", "ר'", "אליעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 4 = ["ר'", "יהודה", "אומר", "משמו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 35).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 38).take 3 = ["אמר", "שמואל", "וכן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 41).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 3 = ["א\"ר", "יוחנן", "הלכה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["טווה", "אדם", "על", "יריכו", "תכלת", "לציציתו"]) ∧
    (maxTool «rabbi-eliezer-b-hyrcanus» = 0 ∧ maxTool «rabbi-yehudah-b-ilai» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 47).take 5 = ["הלכה", "בין", "באבן", "בין", "בפלך"]) ∧
    (halakhaAllows 2 = true ∧ halakhaAllows 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpinningTekhelotOnTheFestival
