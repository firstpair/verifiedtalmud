import VerifiedTalmud.Catalog
/-! 114b:7. The reply applies both the positive command and the prohibition to labor. Counting both changes the number of commands for labor alone. On this answer, applying two commands to labor leaves the set of covered activities unchanged. The extra verse alone does not overturn Rabbi Yoḥanan’s permission to trim vegetables. -/
namespace Talmud.TwoCommandsOnTheDayOfAtonement
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "יוה\"כ", "שחל", "להיות", "בשבת", "מותר", "בקניבת", "ירק", "מיתיבי", "מנין", "ליוה\"כ", "שחל", "להיות", "בשבת", "שאסור", "בקניבת", "ירק", "ת\"ל", "שבתון", "שבות", "למאי", "אילימא", "למלאכה", "והכתיב", "לא", "תעשה", "כל", "מלאכה", "אלא", "לאו", "בקניבת", "ירק", "לא", "לעולם", "למלאכה", "ולעבור", "עליה", "בעשה", "ול\"ת"]

def prohibitions (labor : Bool) := if labor then 1 else 0
def both (labor : Bool) := 2 * prohibitions labor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 39).take 7 = ["לא", "לעולם", "למלאכה", "ולעבור", "עליה", "בעשה", "ול\"ת"]) ∧
    (both l ≠ prohibitions l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 12).take 3 = ["מותר", "בקניבת", "ירק"] ∧
     (words.drop 35).take 7 = ["אלא", "לאו", "בקניבת", "ירק", "לא", "לעולם", "למלאכה"]) ∧
    (decide (0 < both l) = decide (0 < prohibitions l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoCommandsOnTheDayOfAtonement
