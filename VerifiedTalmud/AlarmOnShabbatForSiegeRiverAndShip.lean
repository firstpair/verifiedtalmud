import VerifiedTalmud.Catalog
/-! 19a:5. Danger 0 is a city besieged by gentiles, 1 a flooding river, 2 a ship in distress, 3 a plague; the flag says the ruling follows Shimon HaTimni. The first three are listed by the mishna; Rabbi Yosei adds that the alarm is a call for help, not a cry. Only Shimon HaTimni adds a plague, and the Sages did not agree with him. -/
namespace Talmud.AlarmOnShabbatForSiegeRiverAndShip
open Catalog

def words : List String := ["על", "אלו", "מתריעין", "בשבת", "על", "עיר", "שהקיפוה", "נכרים", "או", "נהר", "ועל", "הספינה", "המיטרפת", "בים", "ר'", "יוסי", "אומר", "לעזרה", "ולא", "לצעקה", "שמעון", "התימני", "אומר", "אף", "על", "הדבר", "ולא", "הודו", "לו", "חכמים:"]

abbrev alarmOnShabbat (danger : Nat) (timniView : Bool) : Bool := danger ≤ 2 || (danger == 3 && timniView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 1 = ["יוסי"]) else
  if p = «shimon-hatimni» then decide ((words.drop 20).take 2 = ["שמעון", "התימני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 4).take 10 = ["על", "עיר", "שהקיפוה", "נכרים", "או", "נהר", "ועל", "הספינה", "המיטרפת", "בים"]) ∧
    (alarmOnShabbat 0 false = true ∧ alarmOnShabbat 2 false = true ∧ alarmOnShabbat 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 20).take 10 = ["שמעון", "התימני", "אומר", "אף", "על", "הדבר", "ולא", "הודו", "לו", "חכמים:"]) ∧
    (alarmOnShabbat 3 a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AlarmOnShabbatForSiegeRiverAndShip
