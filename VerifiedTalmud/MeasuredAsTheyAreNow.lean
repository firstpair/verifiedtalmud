import VerifiedTalmud.Catalog
/-! 54a:8–9. Rav, Rabbi Ḥiyya and Rabbi Yoḥanan measure by the present volume. Shmuel, Rabbi Shimon bar Rabbi and Reish Lakish measure by the original volume. Meat that was below the measure and swelled to it is impure from now on, which fits measuring by the present volume. -/
namespace Talmud.MeasuredAsTheyAreNow
open Catalog

def paragraph8 : List String := ["רב", "ורבי", "חייא", "ורבי", "יוחנן", "אמרי", "משתערין", "כמות", "שהן", "שמואל", "ורבי", "שמעון", "בר", "רבי", "וריש", "לקיש", "אמרי", "משתערין", "לכמות", "שהן"]
def paragraph9 : List String := ["מיתיבי", "בשר", "העגל", "שלא", "היה", "בו", "כשיעור", "ותפח", "ועמד", "על", "כשיעור", "טהור", "לשעבר", "וטמא", "מיכן", "ולהבא"]

def words : List String := paragraph8 ++ paragraph9
abbrev asNow (p : Person) : Bool := if p = «rav» ∨ p = «rabbi-chiyya» ∨ p = «rabbi-yochanan-b-napacha» then true else false
abbrev impureFromNow (swelledToMeasure measuredAsNow : Bool) := swelledToMeasure && measuredAsNow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "ורבי", "חייא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["ורבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["ורבי", "יוחנן", "אמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["שמואל", "ורבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 11).take 3 = ["שמעון", "בר", "רבי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 3 = ["משתערין", "לכמות", "שהן"]) ∧
    (asNow «rav» = true ∧ asNow «rabbi-chiyya» = true ∧ asNow «rabbi-yochanan-b-napacha» = true ∧ asNow «shmuel-(amora)» = false ∧ asNow «rabbi-shimon-b-rabbi» = false ∧ asNow «rabbi-shimon-b-lakish» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 5 = ["טהור", "לשעבר", "וטמא", "מיכן", "ולהבא"]) ∧
    (impureFromNow true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeasuredAsTheyAreNow
